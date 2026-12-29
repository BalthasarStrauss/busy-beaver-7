(* SBC7_922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_922_00 : ~halts (TM_from_str "1RB---_1RC0LD_0LC0RD_0RE1RB_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_922_01 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1LB1RD_1RF1RA_0LD0RG_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_922_02 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1LB1RD_1RF1RA_0RC0RG_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_922_03 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1LB1RD_1RF1RA_1LB0RG_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_922_04 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1RE1LC_0RF1LA_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_922_05 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RF_1LB1RE_1LB0RG_1RE1RA_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_922_06 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1LF_0LE1LB_1RA1RE_0RG1RF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_922_07 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RF_0LE1LB_1RA1RE_1LC0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_922_08 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LA_1RE0LG_1LF0RC_0RG0LB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_922_09 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LA_1RE0LG_1LF0RC_1RD0LB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_922_10 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_922_11 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_922_12 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LF_1RE0LG_1LC1RA_0LB0RB_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_922_13 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LF_1RE0LG_1LC1RA_0LB0RB_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_922_14 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LF_1RE0LG_1LC1RA_0LB0RB_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
