(* SBC7_6346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6346_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_1RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_1LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_6346_01 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_1RD1RG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_1LD1LG_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6346_02 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_1RD1RG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_1LD1LG_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6346_03 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LG_1LB0RA_1RD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RG_1RB0LA_1LD1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_6346_04 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LC_1RE0LB_0LE1RA_---1RG_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RC_1LE0RB_0RE1LA_---1LG_1RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6346_05 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_0LE0LC_1LA1LB_---1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_0RE0RC_1RA1RB_---1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6346_06 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_0LE1RB_1LA0LB_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_0RE1LB_1RA0RB_0LG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6346_07 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_0LE1RB_1RA0LB_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_0RE1LB_1LA0RB_0LG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=01111 *)
Lemma sbc7_6346_08 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_1LE1LB_1LA0LC_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_1RE1RB_1RA0RC_0LG1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [0;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=01111 *)
Lemma sbc7_6346_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_1LE1LB_1LA0LC_1RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_1RE1RB_1RA0RC_1LG1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [0;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=01111 *)
Lemma sbc7_6346_10 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_1LE1LB_1LA0LG_1RE1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_1RE1RB_1RA0RG_1LE1LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [0;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=01111 *)
Lemma sbc7_6346_11 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_1LE1LB_1RD0LC_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_1RE1RB_1LD0RC_0LG1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [0;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=01111 *)
Lemma sbc7_6346_12 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LD_1LE1LB_1RD0LC_1RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RD_1RE1RB_1LD0RC_1LG1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [0;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6346_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE0RD_0RB0LD_1RA0LD_---1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6346_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE0RD_0RB0LD_1RD0LD_---1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
