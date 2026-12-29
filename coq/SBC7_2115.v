(* SBC7_2115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2115_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RA_0LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LA_0RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RA_0LA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LA_0RA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RA_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LA_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RE_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LE_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2115_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RE_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LE_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RE_0LA0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LE_0RA0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RE_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LE_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_1RB1RE_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_1LB1LE_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2115_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LG_0RG1RF_1RB---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RG_0LG1LF_1LB---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LG_1RB1RF_1RB---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RG_1LB1LF_1LB---_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2115_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LG_1RB1RF_1RB---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RG_1LB1LF_1LB---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2115_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_0RF0RE_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_0LF0LE_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2115_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_0RF0RE_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_0LF0LE_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2115_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_0RF0RE_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_0LF0LE_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2115_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_0RF0RE_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_0LF0LE_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
