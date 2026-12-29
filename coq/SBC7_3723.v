(* SBC7_3723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_00 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0RG_0LB0RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0LG_0RB0LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0RG_0LB0RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0LG_0RB0LF_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_02 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0RG_0LB1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0LG_0RB1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_03 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB0RG_0LB1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB0LG_0RB1LC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3723_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB1LG_0LB1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB1RG_0RB1LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3723_05 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB1LG_0LB1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB1RG_0RB1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_06 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB1RG_0LB1LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB1LG_0RB1RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LA_1LE0RF_0LB1RG_0LB1RC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RA_1RE0LF_0RB1LG_0RB1LC_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3723_08 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE0RE_0LB1RC_---1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE0LE_0RB1LC_---1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_09 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE0RF_0LB1RG_1LB0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE0LF_0RB1LG_1RB0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_10 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE0RF_0LB1RG_1LB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE0LF_0RB1LG_1RB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3723_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE1LB_0LB0RC_1LG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE1RB_0RB0LC_1RG0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3723_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE1LF_0LB1RG_1RC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE1RF_0RB1LG_1LC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3723_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE1LF_0LB1RG_1RC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE1RF_0RB1LG_1LC0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3723_14 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE1RC_0LB1RG_---0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE1LC_0RB1LG_---0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
