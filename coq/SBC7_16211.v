(* SBC7_16211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16211_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16211_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16211_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB1RE_0LD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB1LE_0RD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16211_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB1RE_0LD0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB1LE_0RD0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16211_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_1LD0RC_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_1RD0LC_0RA1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16211_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0RG_1LD1LB_---0RE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0LG_1RD1RB_---0LE_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16211_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RF_0LA0RA_1LD1LG_0RC0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LF_0RA0LA_1RD1RG_0LC0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16211_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RF_0LA0RG_1RB1LG_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16211_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16211_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RA_0RB1LG_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA0LA_0LB1RG_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16211_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0LG_1LB0RF_0LA0RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0RG_1RB0LF_0RA0LD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16211_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0RD_1LB0LF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0LD_1RB0RF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16211_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0RD_1LB0LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0LD_1RB0RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16211_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0RD_1LB0LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0LD_1RB0RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16211_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0RD_1LB0LF_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0LD_1RB0RF_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
