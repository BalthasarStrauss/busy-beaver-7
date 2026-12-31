(* SBC7_9361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9361_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RB_0LF0LD_1LC1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LB_0RF0RD_1RC1RA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RB_0LF0LD_1LC1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LB_0RF0RD_1RC1LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RB_0LF1LC_1RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LB_0RF1RC_1LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF---_0RA0LD_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF---_0LA0RD_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF---_0RG0LD_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF---_0LG0RD_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF---_1RA0LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF---_1LA0RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9361_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF---_1RA0LD_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF---_1LA0RD_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF0LB_0RA0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF0RB_0LA0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF0LB_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF0RB_0LA0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF0RB_0RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF0LB_0LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9361_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF0RB_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF0LB_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF0RB_0RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF0LB_0LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF1LB_0RA0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF1RB_0LA0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF1LB_0RA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF1RB_0LA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9361_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA0RD_0LF1RB_0RA0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA0LD_0RF1LB_0LA0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
