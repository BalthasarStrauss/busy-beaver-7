(* SBC7_4987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4987_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_01 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4987_02 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1RE0LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1LE0RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_03 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0LG0LF_1RE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0RG0RF_1LE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_04 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0RC0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0LC0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0RC0LF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0LC0RF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_0RG0LF_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_0LG0RF_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_07 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LA0LF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RA0RF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4987_08 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LG0LF_1LD0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RG0RF_1RD0RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4987_09 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LG0LF_1LD0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RG0RF_1RD0RC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4987_10 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LG0LF_1LD0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RG0RF_1RD0RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4987_11 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LG0LF_1LD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RG0RF_1RD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4987_12 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA1LE_1LG0LF_1RE0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA1RE_1RG0RF_1LE0RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4987_13 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LE0LG_1LF0RB_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4987_14 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LE0LG_1LF0RB_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RE0RG_1RF0LB_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
