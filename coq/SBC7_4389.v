(* SBC7_4389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4389_00 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RF_0LE1RF_0RF1LC_0LA1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LF_0RE1LF_0LF1RC_0RA1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4389_01 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RF_0LE1RF_1RB1LC_0LA1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LF_0RE1LF_1LB1RC_0RA1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4389_02 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RB_1LE1LC_---0LF_0LA1LD_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4389_03 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RB_1LE1LC_---0LF_0LA1LD_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4389_04 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RB_1LE1LC_---0LF_0LA1LD_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4389_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0RE_0LE0LE_1RA1LF_0LE0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_4389_06 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_1LD1LE_0LF0LA_1LA1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1RA1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_4389_07 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_1LD1LE_0LF0LA_1LB1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1RB1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_4389_08 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_1LD1LE_0LF0LA_1LB1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1RB1RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_4389_09 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_1LD1LE_0LF0LA_1RB1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD1LB_1RD1RE_0RF0RA_1LB1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4389_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD1RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4389_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LE0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RE0RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4389_12 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RA---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LA---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4389_13 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4389_14 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
