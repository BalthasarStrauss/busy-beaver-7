(* SBC7_3244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF0RF_0RG0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF0LF_0LG0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3244_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF0RG_0LG0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF0LG_0RG0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LB_0LA0RG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RB_0RA0LG_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LB_0LA1LG_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RB_0RA1RG_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LB_0LA1RG_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RB_0RA1LG_1RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3244_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LB_0RG0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RB_0LG0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1LF1LG_0LA1RE_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1RF1RG_0RA1LE_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RC_1RF1LB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LC_1LF1RB_0RF1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA0RG_1LF0RA_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA0LG_1RF0LA_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3244_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LE_1LF0RG_0LA0LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RE_1RF0LG_0RA0RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3244_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LE_1LF0RG_0LA0LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RE_1RF0LG_0RA0RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3244_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LE_1LF0RG_0LA0LF_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RE_1RF0LG_0RA0RF_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3244_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1LE_1LF1RG_0LA0LF_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1RE_1RF1LG_0RA0RF_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3244_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LA1RG_1LF1LB_0LA0LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RA1LG_1RF1RB_0RA0RF_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3244_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE0RC_0LF0LF_1LG1LB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE0LC_0RF0RF_1RG1RB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
