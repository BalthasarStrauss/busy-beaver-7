(* SBC7_3930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_01 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1LD_0LE0LG_1LF0RE_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1RD_0RE0RG_1RF0LE_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1LD_1LE0LG_0RA0RB_1LA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1RD_1RE0RG_0LA0LB_1RA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_03 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1LD_1LE0LG_1RA0RB_---1LA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1RD_1RE0RG_1LA0LB_---1RA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3930_04 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0LG_0RE---_0LA1LF_0LG0LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0RG_0LE---_0RA1RF_0RG0RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3930_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_0LE1LA_---1RC_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_0RE1RA_---1LC_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_0RE1LA_---1LC_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_0LE1RA_---1RC_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE---_---1LA_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE---_---1RA_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_08 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE0LA_---1LA_0LG0LE_1RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE0RA_---1RA_0RG0RE_1LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_09 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE0LA_---1LA_0LG0LE_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE0RA_---1RA_0RG0RE_1LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE0RA_---1LA_1LG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE0LA_---1RA_1RG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3930_11 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1LA_---1LA_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE1RA_---1RA_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_12 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1LB_---1LA_1LG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE1RB_---1RA_1RG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_13 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1LG_---1LA_1LG0LE_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE1RG_---1RA_1RG0RE_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3930_14 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE1LG_---1LA_1RC0LE_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LB_1RE1RG_---1RA_1LC0RE_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
