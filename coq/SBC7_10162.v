(* SBC7_10162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10162_00 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1RB0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1LB0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10162_01 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1RB0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1LB0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10162_02 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1RB0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1LB0LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10162_03 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1RG0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1LG0LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10162_04 : ~halts (TM_from_str "1RB1LG_0LC1LE_1RE0LD_1LA0RC_0RF0LC_0LD1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1LE0RD_1RA0LC_0LF0RC_0RD1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10162_05 : ~halts (TM_from_str "1RB1LG_0LC1LF_---1RD_0RE0LF_1LF1RB_0LA0RC_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_---1LD_0LE0RF_1RF1LB_0RA0LC_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10162_06 : ~halts (TM_from_str "1RB1LG_0LC1LF_---1RD_0RE0LF_1LF1RB_0LA0RC_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_---1LD_0LE0RF_1RF1LB_0RA0LC_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10162_07 : ~halts (TM_from_str "1RB1LG_0LC1LF_---1RD_0RE0LF_1LF1RB_0LA0RC_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_---1LD_0LE0RF_1RF1LB_0RA0LC_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10162_08 : ~halts (TM_from_str "1RB1LG_0LC1LF_---1RD_0RE0LF_1LF1RB_0LA0RC_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_---1LD_0LE0RF_1RF1LB_0RA0LC_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10162_09 : ~halts (TM_from_str "1RB1LG_0LC1LF_---1RD_0RE0LF_1LF1RB_0LA0RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_---1LD_0LE0RF_1RF1LB_0RA0LC_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10162_10 : ~halts (TM_from_str "1RB1LG_0LC1LF_0LD1RC_1LA0RE_1RF0LD_0RC0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_0RD1LC_1RA0LE_1LF0RD_0LC0RE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10162_11 : ~halts (TM_from_str "1RB1LG_0LC1LF_0LE0RD_1LC0LB_1LF1LD_1LA1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_0RE0LD_1RC0RB_1RF1RD_1RA1LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10162_12 : ~halts (TM_from_str "1RB1LG_0LC1LF_0RF0LD_0LE0RG_1LA1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RF_0LF0RD_0RE0LG_1RA1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10162_13 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LA1RD_1RE0RB_0RC0RE_---0LD_0RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10162_14 : ~halts (TM_from_str "1RB1LG_0LC1LF_1RD1LB_0RE0LA_1RA1RF_0RG---_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
