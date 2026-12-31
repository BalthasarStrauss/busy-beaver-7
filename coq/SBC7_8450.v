(* SBC7_8450.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8450) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_8450_00 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LB1RD_0RE---_1LF0RF_0LA1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RB1LD_0LE---_1RF0LF_0RA1LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_01 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LF1RD_0RE0LB_1LF0RF_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RF1LD_0LE0RB_1RF0LF_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_02 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LF1RD_0RE0LB_1LF0RF_0LA1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RF1LD_0LE0RB_1RF0LF_0RA1LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_03 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RB1RD_0RE---_1LF0RF_0LA1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0LB1LD_0LE---_1RF0LF_0RA1LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_04 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RC1RD_0RE0LB_1LF0RF_0LA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0LC1LD_0LE0RB_1RF0LF_0RA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_05 : ~halts (TM_from_str "1RB1LE_0LC0LG_0RF1RD_0RE0LB_1LC0RG_---1LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0LF1LD_0LE0RB_1RC0LG_---1RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8450_06 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LA0RD_1RC1LB_1RF---_0RA0LD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RA0LD_1LC1RB_1LF---_0LA0RD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8450_07 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LA1RD_0RE---_1LF0RC_0LA0RB_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RA1LD_0LE---_1RF0LC_0RA0LB_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8450_08 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LA1RD_0RE---_1LF0RC_0LA0RB_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RA1LD_0LE---_1RF0LC_0RA0LB_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8450_09 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LA1RD_0RE---_1LF0RC_0LA0RB_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RA1LD_0LE---_1RF0LC_0RA0LB_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8450_10 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LD1RD_0RE---_1LF0RF_0LA0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RD1LD_0LE---_1RF0LF_0RA0LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8450_11 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LD1RD_0RE---_1LF1RB_0LA0RB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RD1LD_0LE---_1RF1LB_0RA0LB_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8450_12 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LD1RD_0RE0RB_1LF1LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1RD1LD_0LE0LB_1RF1RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_13 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RD0RB_0RE0LB_1LF0RF_0LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LD0LB_0LE0RB_1RF0LF_0RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8450_14 : ~halts (TM_from_str "1RB1LE_0LC0LG_1RF1RD_0LA---_1LB0RB_0RE0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_1LF1LD_0RA---_1RB0LB_0LE0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
