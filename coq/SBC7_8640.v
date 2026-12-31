(* SBC7_8640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8640_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LG_0LA0RG_1LF1LB_0LG0LD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RG_0RA0LG_1RF1RB_0RG0RD_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8640_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LG_0RE0LF_1LF0RF_0LC0LB_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RG_0LE0RF_1RF0LF_0RC0RB_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8640_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RA_0RE0LE_1LF0RG_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LA_0LE0RE_1RF0LG_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8640_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RA_0RE0LG_1LF0LB_0LA0RD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LA_0LE0RG_1RF0RB_0RA0LD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8640_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RA_0RE0LG_1LF1RD_0LA0LF_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LA_0LE0RG_1RF1LD_0RA0RF_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8640_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RA_0RE1LE_1LF0RG_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LA_0LE1RE_1RF0LG_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8640_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RA_0RE1RE_1LF0RG_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LA_0LE1LE_1RF0LG_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_8640_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RB_0LA1RF_0LF0RC_0LA0RG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LB_0RA1LF_0RF0LC_0RA0LG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_8640_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RB_0LA1RF_0LF0RC_0LA0RG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LB_0RA1LF_0RF0LC_0RA0LG_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_8640_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RB_1LA1RF_0LF0RC_0LA0RG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LB_1RA1LF_0RF0LC_0RA0LG_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8640_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_0RE0LG_1LF0LB_0LA0LF_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LD_0LE0RG_1RF0RB_0RA0RF_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8640_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_0RE0LG_1LF0LB_0LA0RD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LD_0LE0RG_1RF0RB_0RA0LD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8640_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_0RE0LG_1LF0LB_0LA0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LD_0LE0RG_1RF0RB_0RA0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8640_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RD_0RE0LG_1LF1LB_0LA0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LD_0LE0RG_1RF1RB_0RA0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8640_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_0LA0RG_1LF1RF_0LA0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LE_0RA0LG_1RF1LF_0RA0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
