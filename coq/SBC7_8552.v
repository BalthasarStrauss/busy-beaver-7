(* SBC7_8552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8552_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8552_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0RG_0RC0LD_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0LG_0LC0RD_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
