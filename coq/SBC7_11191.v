(* SBC7_11191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11191_00 : ~halts (TM_from_str "1RB1RC_1RC1LA_0RD1LF_1LE0RE_0LB0RC_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RA_0LD1RF_1RE0LE_0RB0LC_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11191_01 : ~halts (TM_from_str "1RB1RC_1RC1LA_0RD1LG_1RE0RC_1RF1RB_0LB0LC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11191_02 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_---0LE_1LF1LF_1LA0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_---0RE_1RF1RF_1RA0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11191_03 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_---0LE_1LF1LF_1LB0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_---0RE_1RF1RF_1RB0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11191_04 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RE_1RF1LA_0RF0LC_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11191_05 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RE_1RF1LA_0RF0LE_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_11191_06 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RG_0LE0RD_1LF0LE_1LB---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RC_1RD0LG_0RE0LD_1RF0RE_1RB---_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_11191_07 : ~halts (TM_from_str "1RB1RC_1RC1LC_1RD0LG_1LE1LD_1RA0LF_1LD1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RC_1LD0RG_1RE1RD_1LA0RF_1RD1RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_11191_08 : ~halts (TM_from_str "1RB1RC_1RC1LD_0LB1RF_---1LE_0LF0LA_1RG0LA_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_11191_09 : ~halts (TM_from_str "1RB1RC_1RC1LD_0LB1RF_---1LE_0LF1LC_1RG0LA_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;1;0;1;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11191_10 : ~halts (TM_from_str "1RB1RC_1RC1LD_0LD---_1LE0LD_0RF0LB_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11191_11 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD0LF_1LE0RE_0LB1LF_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD0RF_1RE0LE_0RB1RF_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11191_12 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD0LG_1LE0RE_0LB1LF_0RA---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD0RG_1RE0LE_0RB1RF_0LA---_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11191_13 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD0LG_1LE1LF_0LB0RC_0RA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD0RG_1RE1RF_0RB0LC_0LA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11191_14 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD1LF_0LE1LB_0RF0LG_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD1RF_0RE1RB_0LF0RG_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
