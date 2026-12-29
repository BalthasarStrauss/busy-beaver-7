(* SBC7_3867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3867_00 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LD_0RE---_1LF0LA_0LG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RD_0LE---_1RF0RA_0RG0LA_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_01 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LD_0RE---_1LF0RF_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RD_0LE---_1RF0LF_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_02 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_03 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_04 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_05 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_06 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LE_0RE---_1LF0RG_0LC1RB_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RE_0LE---_1RF0LG_0RC1LB_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3867_07 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RC_0RE---_1LF0RA_1LG0RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_08 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RF_1LE0RB_0LA0LC_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_09 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RF_1LE0RB_0LA0RD_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_10 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RF_1LE0RB_0LA1RD_0RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3867_11 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD0RD_0LE0RA_1RB1LC_0LG---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RB_1RD0LD_0RE0LA_1LB1RC_0RG---_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_3867_12 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_0LE0LD_0RB1LC_0RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RB_1RD1LF_0RE0RD_0LB1RC_0LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3867_13 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_3867_14 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0RC_1RE---_1LA1RA_1LA0LG_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.
