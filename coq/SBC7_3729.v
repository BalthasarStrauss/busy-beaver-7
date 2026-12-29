(* SBC7_3729.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3729) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RG_0LB---_1LG0RG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LG_0RB---_1RG0LG_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RG_0LB---_1LG1LC_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LG_0RB---_1RG1RC_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LC_1LE1RG_0LB0RF_0RC1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0RE_1LE1RC_0LB0LG_0LA1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0LE_1RE1LC_0RB0RG_0RA1RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LB_1LE0RE_0LB1LG_0LA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RB_1RE0LE_0RB1RG_0RA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LB_1LE0RG_0LB---_0LA1LD_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RB_1RE0LG_0RB---_0RA1RD_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LB_1LE0RG_0LB---_0LA1LD_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RB_1RE0LG_0RB---_0RA1RD_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LF_1LE1RC_0LB1RG_1LE0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RF_1RE1LC_0RB1LG_1RE0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3729_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB0RE_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB0LE_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3729_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1LC_0LA1LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1RC_0RA1RD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3729_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1RC_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1LC_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3729_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1RC_0LC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1LC_0RC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3729_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1RC_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1LC_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3729_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1RC_1LD1LA_1LA0LD_---0LG_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1LC_1RD1RA_1RA0RD_---0RG_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
