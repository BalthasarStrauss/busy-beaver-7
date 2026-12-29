(* SBC7_5058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5058_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LG_1RF---_1LC1LC_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5058_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1RF_0LF---_0LG1LC_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0LF1LA_0LC---_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0LF1LA_1LC---_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0LF1LA_1LC---_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0LF1LA_1LC---_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0LF1LA_1LC---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0LF1LA_1LC---_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0RF1LA_0LG---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0RF1LA_1LG---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_0RF1LA_1LG---_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_1LF1LA_1RC---_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_1RF1LA_0LC---_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_1RF1LA_1LC---_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5058_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_0RE1LD_1RF1LA_1LC---_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
