(* SBC7_2088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_1RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2088_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RE_0LG---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LE_0RG---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2088_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RE_0LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LE_0RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2088_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RE_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LE_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2088_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RE_0LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LE_0RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2088_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RE_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LE_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2088_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB1LA_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB1RA_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2088_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB1LA_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB1RA_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
