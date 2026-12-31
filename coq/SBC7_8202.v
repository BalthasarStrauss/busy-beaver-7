(* SBC7_8202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8202_00 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RD_1LE1RG_0LF---_0LA0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LD_1RE1LG_0RF---_0RA0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8202_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RG_1LE1RG_0LF---_0LA0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LG_1RE1LG_0RF---_0RA0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8202_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LB0RD_1LE1RG_0LF---_0LA0LE_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RB0LD_1RE1LG_0RF---_0RA0RE_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LF_1LA0RA_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RF_1RA0LA_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_04 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RA---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LA---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8202_07 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RD---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LD---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_10 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8202_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8202_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8202_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
