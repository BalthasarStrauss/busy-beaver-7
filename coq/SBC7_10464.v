(* SBC7_10464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10464_00 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1RA1LA_1RG0RC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10464_01 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1RA1RA_1RG0RC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10464_02 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE1LD_0LC1LF_1RA1RA_1RG0RC_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10464_03 : ~halts (TM_from_str "1RB1RA_0LC1RG_---1RD_0LE1LG_1RF1LD_1LA1LA_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10464_04 : ~halts (TM_from_str "1RB1RA_0LC1RG_---1RD_0LE1LG_1RF1LD_1LA1RA_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10464_05 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA0LD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA0RD_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10464_06 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA0LD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA0RD_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10464_07 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA1LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA1RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10464_08 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA1LD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA1RD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10464_09 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA1LD_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA1RD_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10464_10 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RG_1LD1LE_0LF0LB_0LA1LD_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LG_1RD1RE_0RF0RB_0RA1RD_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10464_11 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10464_12 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA0LD_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA0RD_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10464_13 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA0LD_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA0RD_0LC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10464_14 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA0LD_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA0RD_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
