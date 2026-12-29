(* SBC7_397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_397_00 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_1RE1RF_1LB1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_397_01 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_1RE0LC_1RC0RA_1LD0RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF0LD_1LE0RC_1LC0LA_1RD0LG_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_397_02 : ~halts (TM_from_str "1RB---_0LC0RG_0RF0LD_1LE0LD_1RF0LB_1LD0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0LF0RD_1RE0RD_1LF0RB_1RD0LG_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_397_03 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LC_1LE0RA_1RF0LF_0LD0RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RC_1RE0LA_1LF0RF_0RD0LG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_397_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_0RE0RA_0LC0LC_1RG1LE_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_397_05 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_0RE0RA_0LC0LD_1RB1LE_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_397_06 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_0RE0RA_0LC0LD_1RG1LE_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_397_07 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_0RE0RA_1LB0LC_1LG0LD_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_397_08 : ~halts (TM_from_str "1RB---_0LC0RG_1LF1RD_0RE0RA_1LB0LC_1RD0LD_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_397_09 : ~halts (TM_from_str "1RB---_0LC0RG_1RB1RD_1LE1LD_1RF0LD_1RA0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_397_10 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0RB_1LB1RF_0RB1RA_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_397_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0RC_1LE0RB_1RC0LF_1LD0LA_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_397_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1LD_0LB1LD_1RC1RF_0RA0RE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_397_13 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1LD_0LB1LD_1RC1RF_0RA0RE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_397_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1LD_0LB1LD_1RC1RF_1LB0RE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.
