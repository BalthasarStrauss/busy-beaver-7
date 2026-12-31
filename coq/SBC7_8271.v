(* SBC7_8271.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8271) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_0LF0LC_1RA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_0RF0RC_1LA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_0LF0LC_1RA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_0RF0RC_1LA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_0LF0LC_1RA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_0RF0RC_1LA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_0LF0LC_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_0RF0RC_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_0LF0LC_1RA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_0RF0RC_1LA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8271_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LA0LF_0LG1RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RA0RF_0RG1LE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8271_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LA0LF_0LG1RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RA0RF_0RG1LE_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8271_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LB0LF_0LG0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RB0RF_0RG0LE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_08 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LF0LC_0LG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RF0RC_0RG1LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_09 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LF0LC_1LG1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RF0RC_1RG1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_10 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LF0LC_1LG1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RF0RC_1RG1LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8271_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LA1RD_0LE0RB_1LF0LC_1RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RA1LD_0RE0LB_1RF0RC_1LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8271_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8271_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_---0LC_1RF1LG_0RG0LB_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_---0RC_1LF1RG_0LG0RB_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8271_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_0LF0RB_0RG1LD_1LA1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_0RF0LB_0LG1RD_1RA1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
