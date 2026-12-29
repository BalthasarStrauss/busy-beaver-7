(* SBC7_7207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7207_00 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LC_0RC1LF_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RC_0LC1RF_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7207_01 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LE_0RC0LE_0LG0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RE_0LC0RE_0RG0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7207_02 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LE_0RC0LE_0LG1LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RE_0LC0RE_0RG1RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7207_03 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LE_0RC0RB_0LG0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RE_0LC0LB_0RG0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7207_04 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LE_0RC1LF_0LG0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RE_0LC1RF_0RG0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7207_05 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LE_0RC1LF_0LG1LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RE_0LC1RF_0RG1RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_7207_06 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LE_0RC1LF_0LG1LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RE_0LC1RF_0RG1RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7207_07 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC0LE_0LG0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC0RE_0RG0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_08 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC0LE_0LG1LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC0RE_0RG1RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_09 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC0LE_0LG1LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC0RE_0RG1RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_10 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC0RB_0LG0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC0LB_0RG0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_11 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC0RB_0LG1LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC0LB_0RG1RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_12 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC1LF_0LG0LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC1RF_0RG0RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_13 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC1LF_0LG1LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC1RF_0RG1RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7207_14 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0LF_0RC1LF_0LG1LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0RF_0LC1RF_0RG1RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
