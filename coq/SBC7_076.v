(* SBC7_076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 76) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_076_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LG0LC_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RG0RC_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_076_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LG0LG_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RG0RG_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LF0RA_1LG0LC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RF0LA_1RG0RC_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RB0RA_0LG0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LB0LA_0RG0RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_076_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RB0RA_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LB0LA_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RB0RE_0LG0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LB0LE_0RG0RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RF_0RF1LA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LF_0LF1RA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_076_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_1LA0RF_1RB0LG_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_1RA0LF_1LB0RG_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_1LA0RF_1RB1LD_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_1RA0LF_1LB1RD_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_076_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD0LG_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD0RG_0LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_076_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0RD0RB_1LG0LC_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0LD0LB_1RG0RC_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_076_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0RF0RB_1LD1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0LF0LB_1RD1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_076_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE1LF_0LA0RB_0LC0LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE1RF_0RA0LB_0RC0RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_076_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE1LF_0LA0RB_0RC0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE1RF_0RA0LB_0LC0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.
