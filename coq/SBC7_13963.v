(* SBC7_13963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13963_00 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13963_01 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_0LA0RA_1RF0LB_0RD---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13963_02 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_0LA0RF_1RF0LB_0RD---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13963_03 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13963_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13963_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13963_06 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0LD_0LA0LF_0RF0RA_1LG1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0RD_0RA0RF_0LF0LA_1RG1LC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13963_07 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0LD_0LA0LF_1RF0RA_1LG1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0RD_0RA0RF_1LF0LA_1RG1LC_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13963_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0LD_0LA0LG_1RF0RA_1LF1LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0RD_0RA0RG_1LF0LA_1RF1RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13963_09 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0RA_1LA0LF_1LF0LG_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0LA_1RA0RF_1RF0RG_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13963_10 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0RA_1LA0LF_1LF0RA_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0LA_1RA0RF_1RF0LA_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13963_11 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0RA_1LA0LF_1LF0RA_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0LA_1RA0RF_1RF0LA_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13963_12 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD0RA_1LA0LF_1LF1LB_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD0LA_1RA0RF_1RF1RB_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13963_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RC_0LA1LB_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD1LC_0RA1RB_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13963_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RC_0LA1LB_1LF0RA_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_1LD1LC_0RA1RB_1RF0LA_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
