(* SBC7_2297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE0RF_1RD0LG_0RE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1RE0LF_1LD0RG_0LE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE0LG_---0RF_0RB0RD_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE0RG_---0LF_0LB0LD_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2297_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE0LG_---0RF_0RB0RD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE0RG_---0LF_0LB0LD_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE0LG_---0RF_0RB0RD_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE0RG_---0LF_0LB0LD_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2297_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_---1LF_0LG0LA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_---1RF_0RG0RA_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2297_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_---1LF_0LG0LA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_---1RF_0RG0RA_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2297_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_---1LF_1LG0LA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_---1RF_1RG0RA_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RE_0RB0LF_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE0LE_0LB0RF_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RG_0LB0LF_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE0LG_0RB0RF_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RG_0LG0LF_0LD---_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE0LG_0RG0RF_0RD---_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2297_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RG_1RD0LF_0LD---_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE0LG_1LD0RF_0RD---_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2297_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LC_0RE1LA_1LC1RF_0RG0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2297_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LC_0RE1LA_1RB1RF_0RG0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2297_13 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA0LD_0LE0RA_1LA1LF_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA0RD_0RE0LA_1RA1RF_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2297_14 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA0LD_0LE0RA_1LA1LF_1LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA0RD_0RE0LA_1RA1RF_1RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
