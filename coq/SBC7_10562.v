(* SBC7_10562.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10562) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10562_00 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RE0LD_1LB1LB_0RB0RA_0LC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_1LE0RD_1RB1RB_0LB0LA_0RC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10562_01 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1RA1LE_0LG0LF_1LC0LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1LA1RE_0RG0RF_1RC0RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10562_02 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_1LB1LB_0RF0RA_1RE---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_1RB1RB_0LF0LA_1LE---_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10562_03 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA1LD_1LB1LE_0LC0LF_1LD0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA1RD_1RB1RE_0RC0RF_1RD0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10562_04 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RG0LD_1RE0LA_0RF0LA_---1RC_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10562_05 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LE0LD_0RC1RF_0RA---_0LB0LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_1RE0RD_0LC1LF_0LA---_0RB0RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10562_06 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LE0LD_1LC1LG_1LF0RF_1RE1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_0RE0RD_1RC1RG_1RF0LF_1LE1LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10562_07 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LE0LD_1LC1LG_1LF0RF_1RE1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LA_0RE0RD_1RC1RG_1RF0LF_1LE1LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10562_08 : ~halts (TM_from_str "1RB1RA_1LC1RB_---0LD_0LE1LD_1RF1LE_0RA1RG_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10562_09 : ~halts (TM_from_str "1RB1RA_1LC1RB_---0LD_1LE1LD_1RF0LE_1RG0RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10562_10 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10562_11 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10562_12 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LE1RD_1LE0RB_---1LF_1RE0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LB_0RE1LD_1RE0LB_---1RF_1LE0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10562_13 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RF0LD_1LE0LG_1RA1LG_1RB0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10562_14 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RF0LD_1LE0LG_1RA1RC_1RB0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
