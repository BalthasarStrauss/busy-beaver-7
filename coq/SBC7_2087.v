(* SBC7_2087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2087_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RD0RE_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LD0LE_0RA0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2087_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LF_1RD0RE_0LA0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0RF_1LD0LE_0RA0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2087_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LB0LF_1RB1LA_0LA0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RB0RF_1LB1RA_0RA0LD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2087_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LB0LF_1RB1LE_0LA0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RB0RF_1LB1RE_0RA0LD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2087_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LE1RE_0RF0LD_1RB0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RE1LE_0LF0RD_1LB0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2087_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RA_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LA_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2087_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RA_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LA_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2087_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RA_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LA_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2087_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RA_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LA_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2087_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RA_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LA_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2087_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RE_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LE_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2087_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RE_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LE_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2087_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RE_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LE_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2087_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_0RF0RE_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_0LF0LE_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2087_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LF_1RB0RA_0LG---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LA_1RA0RF_1LB0LA_0RG---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
