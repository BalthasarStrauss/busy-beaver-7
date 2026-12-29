(* SBC7_5055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5055_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1LE---_1RG0LF_0LB1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5055_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1LE---_1RG0LF_0RE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5055_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1LE---_1RG0LF_0RF1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_0LG1LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5055_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
