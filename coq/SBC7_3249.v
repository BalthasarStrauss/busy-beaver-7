(* SBC7_3249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3249_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA1LE_1LF1LB_0LA0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA1RE_1RF1RB_0RA0LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3249_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA1LE_1LF1LB_0LA0RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA1RE_1RF1RB_0RA0LD_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3249_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA1LE_1LF1LB_0LA1LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA1RE_1RF1RB_0RA1RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3249_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LA1LE_1LF1LB_0LA1LF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RA1RE_1RF1RB_0RA1RF_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_3249_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0LF_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0RF_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_3249_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0LF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0RF_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA0RD_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA0LD_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA1LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA1RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA1LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA1RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA1LF_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA1RF_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3249_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RG_1LD1LE_1LF1LB_0LA1LF_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LG_1RD1RE_1RF1RB_0RA1RF_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3249_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LC_0LA1RG_1RF1RF_1LG0RB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_3249_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LC_1LA0LF_1LD0RA_1LG0RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RC_1RA0RF_1RD0LA_1RG0LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;1] 15000%N. Qed.
