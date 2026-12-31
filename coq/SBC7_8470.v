(* SBC7_8470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_8470_00 : ~halts (TM_from_str "1RB1LE_0LC1LB_1LF1LD_1RC1RE_0LC0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RB_1RF1RD_1LC1LE_0RC0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8470_01 : ~halts (TM_from_str "1RB1LE_0LC1LC_0LA1RD_0RE---_1LF0RC_0RB0LG_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RC_0RA1LD_0LE---_1RF0LC_0LB0RG_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8470_02 : ~halts (TM_from_str "1RB1LE_0LC1LC_0LA1RD_0RE0LF_1LF0RC_0RB1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RC_0RA1LD_0LE0RF_1RF0LC_0LB1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8470_03 : ~halts (TM_from_str "1RB1LE_0LC1LC_0RG0LD_1RE1LA_0RF---_1LA1RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8470_04 : ~halts (TM_from_str "1RB1LE_0LC1LD_---1LD_1RA0LB_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8470_05 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LA1RD_0RE0LF_1LC1RB_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RA1LD_0LE0RF_1RC1LB_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8470_06 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LA1RD_0RE0LF_1LC1RB_0RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RA1LD_0LE0RF_1RC1LB_0LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8470_07 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LA1RD_0RE0LF_1LC1RB_0RG0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RA1LD_0LE0RF_1RC1LB_0LG0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8470_08 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LA1RD_0RE0LF_1LC1RD_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RA1LD_0LE0RF_1RC1LD_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8470_09 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LA1RD_0RE0LG_1LC1LF_0RC---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RA1LD_0LE0RG_1RC1RF_0LC---_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_8470_10 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LD0RD_0RE0RF_1RF1LG_1LB1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8470_11 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8470_12 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LF1RD_0RE0RB_1LF1RB_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RF1LD_0LE0LB_1RF1LB_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8470_13 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LF1RD_0RE0RC_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RF1LD_0LE0LC_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8470_14 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LF1RD_0RE0RE_1LF1RB_0LA0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RD_0RF1LD_0LE0LE_1RF1LB_0RA0LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
