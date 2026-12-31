(* SBC7_10200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LG_0RE0LF_1LF0LB_0LA0RA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RG_0LE0RF_1RF0RB_0RA0LA_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10200_01 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LG_0RE0LF_1LF1RD_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RG_0LE0RF_1RF1LD_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_02 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LC_1LF0LB_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RC_1RF0RB_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10200_03 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LC_1LF0LB_0LA0LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RC_1RF0RB_0RA0RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10200_04 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LC_1LF0LB_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RC_1RF0RB_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LC_1LF0LB_0LA0LF_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RC_1RF0RB_0RA0RF_0RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10200_06 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LC_1LF1RD_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RC_1RF1LD_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10200_07 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LC_1LF1RD_0LA0LF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RC_1RF1LD_0RA0RF_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10200_08 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LG_1LF0LB_0LA0LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RG_1RF0RB_0RA0RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10200_09 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_0RE0LG_1LF1RD_0LA0LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_0LE0RG_1RF1LD_0RA0RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_10 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LD0LE_1LF0RF_0LA0LF_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_1RD0RE_1RF0LF_0RA0RF_0LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_11 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LD0LE_1LF0RF_0LA0LF_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_1RD0RE_1RF0LF_0RA0RF_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_12 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LD0LE_1LF1RB_0LA0LF_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_1RD0RE_1RF1LB_0RA0RF_0LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10200_13 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LD0LE_1LF1RB_0LA0LF_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_1RD0RE_1RF1LB_0RA0RF_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10200_14 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RA_1LE0RC_1LF0LE_0LA0LF_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LA_1RE0LC_1RF0RE_0RA0RF_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
