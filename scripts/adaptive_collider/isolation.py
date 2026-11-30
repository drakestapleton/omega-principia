"""Linux AArch64 rule launcher. The only application I/O is stdin and stdout."""
import os
import platform
import struct
import subprocess

# classic BPF for seccomp_data: errno=EPERM for all other system calls.
# Exec permits bwrap's initial exec of the single read-only mounted ELF.
def rule_filter():
    code = []
    def ins(op,yes,no,k):
        code.append(struct.pack("=HBBI",op,yes,no,k))
    deny=0x00050001
    allow=0x7fff0000
    ins(0x20,0,0,4)
    ins(0x15,1,0,0xc00000b7)  # AUDIT_ARCH_AARCH64
    ins(0x06,0,0,deny)
    ins(0x20,0,0,0)
    for nr in (93,94,221):    # exit, exit_group, execve
        ins(0x15,0,1,nr)
        ins(0x06,0,0,allow)
    for nr,fd in ((63,0),(64,1)):
        ins(0x15,0,4,nr)
        ins(0x20,0,0,16)
        ins(0x15,0,1,fd)
        ins(0x06,0,0,allow)
        ins(0x06,0,0,deny)
    ins(0x06,0,0,deny)
    return b"".join(code)


def isolated(path,data,timeout):
    if platform.machine()!="aarch64":
        raise RuntimeError("registered rule sandbox requires Linux AArch64")
    fd=os.memfd_create("rule-syscalls")
    try:
        os.write(fd,rule_filter())
        os.lseek(fd,0,0)
        cmd=["prlimit","--cpu=5:5","--as=268435456:268435456","--","bwrap","--unshare-all",
             "--die-with-parent","--as-pid-1","--clearenv","--ro-bind",str(path),"/rule","--chdir","/",
             "--seccomp",str(fd),"--","/rule"]
        return subprocess.run(cmd,input=data,capture_output=True,check=True,timeout=timeout,
                              pass_fds=(fd,),env={"PATH":os.defpath}).stdout
    finally:
        os.close(fd)
