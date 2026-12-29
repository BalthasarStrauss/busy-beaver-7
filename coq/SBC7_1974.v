(* SBC7_1974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1974_00 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RE_1RC1LD_1RF0RC_1RA0LG_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1974_01 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RE_1RC1LF_0RA1RG_0LC1LD_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1974_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RE_1RC1LF_0RA1RG_0LC1LD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1974_03 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RE_1RC1LG_0LE1RF_0RA0RC_0LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1974_04 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1974_05 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_0LE1LD_1RE1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_1974_06 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_1LE0LA_1RF0RG_0RA0RE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1974_07 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_1RE0LG_1RC0RE_0RA0RD_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1974_08 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_1RE1LG_1RC0RE_0RA0RD_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_1974_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_0LE0LD_1RF0LC_0RC0RA_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD1LG_0RE0RD_1LF0RC_0LC0LA_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1974_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_0LE0RF_1RF1LD_0RC0LC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1974_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1974_12 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_0LE1LD_1RF1RG_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1974_13 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_0LE1LD_1RF1RG_1RC0RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_1974_14 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_1LE0LA_1LF0RF_0RC1RE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
