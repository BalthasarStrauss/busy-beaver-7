(* SBC7_9262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LA_0LF0RC_1RC0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RA_0RF0LC_1LC0RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LA_0LF0RC_1RC0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RA_0RF0LC_1LC0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LB_0LF0RC_1LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RB_0RF0LC_1RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LB_0LF0RD_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RB_0RF0LD_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LB_0LF0RD_1LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RB_0RF0LD_1RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LB_0LF0RD_1LA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RB_0RF0LD_1RA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9262_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LB_1LF0RC_1LA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RB_1RF0LC_1RA0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9262_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LB_1LF0RD_1LA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RB_1RF0LD_1RA0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LE_0LF0RC_1LA0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RE_0RF0LC_1RA0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1LG_0LF0RD_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1RG_0RF0LD_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1RB_0LF0RC_1LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1LB_0RF0LC_1RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1RB_0LF0RD_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1LB_0RF0LD_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1RB_0LF0RD_1LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1LB_0RF0LD_1RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9262_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1RB_0LF0RD_1LA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1LB_0RF0LD_1RA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9262_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA1RB_1LF0RC_1LA0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA1LB_1RF0LC_1RA0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
