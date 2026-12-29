(* SBC7_831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_831_00 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LC_1RA1RE_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_831_01 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LC_1RG0LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_831_02 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LC_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_831_03 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LC_1RG1RE_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_831_04 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LF_1RA0LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_831_05 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LF_1RG0LD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_831_06 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LF_1RF1LF_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_831_07 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LC_1RA1RA_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_831_08 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LC_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_831_09 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LF_1RG0LD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_831_10 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE0RE_0LF1RC_1LC0RC_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_831_11 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE1LC_1RE1RF_1RB1LB_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_831_12 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE1LC_1RF1RC_0LG1RA_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_831_13 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE1LC_1RF1RC_0RA1RA_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_831_14 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_1LE1LC_1RF1RC_1LC1RA_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
