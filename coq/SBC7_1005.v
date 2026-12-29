(* SBC7_1005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1005_00 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1LE_0LE1RF_0LB0RC_0RG0RA_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1005_01 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RG0RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG0RG_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_03 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG0RG_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_04 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_05 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG1RA_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_06 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG1RA_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1005_07 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG1RF_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_08 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_0RE0RC_1RF0LG_0LG1LA_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_09 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_1RE0RC_0RF0LF_1LG0RG_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_10 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RD_1RE0RC_0RF0LF_1RG1LG_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_11 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RE_0RE1RF_1LF0RC_0LG1LA_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_12 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RE_0RE1RF_1LF0RC_0LG1LA_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1005_13 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RE_0RE1RF_1LF0RC_0LG1LA_0LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1005_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RG_1RE0LF_1LD1RA_0LD1LD_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
