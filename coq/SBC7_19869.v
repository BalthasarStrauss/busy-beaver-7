(* SBC7_19869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19869_00 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RB0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LB0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_01 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19869_02 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RB1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LB1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_03 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RD0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LD0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_04 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RD0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LD0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_05 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_0LB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_0RB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_06 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_0LB0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_0RB0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_07 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_08 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RB0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LB0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_09 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RB1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LB1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RB1LG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LB1RG_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_12 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19869_13 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19869_14 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
