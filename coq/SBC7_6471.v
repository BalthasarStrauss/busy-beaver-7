(* SBC7_6471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6471_00 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD---_1LE1LA_0RG0LB_0LB1RE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6471_01 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD0LE_0LC---_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6471_02 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD0RC_1LE0RB_1RC0LB_1LG0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6471_03 : ~halts (TM_from_str "1RB0RF_1RC1LG_0LD---_0LB0LE_1RF1LE_1RA0RG_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_6471_04 : ~halts (TM_from_str "1RB0RF_1RC1LG_0LD---_1RF1LE_1RA0LB_1RG0RC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_6471_05 : ~halts (TM_from_str "1RB0RF_1RC1LG_0LD---_1RF1LE_1RA0LB_1RG1RF_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6471_06 : ~halts (TM_from_str "1RB0RF_1RC1LG_0LD0LA_0LF0LE_1LC1LD_0RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_0RD0RA_0RF0RE_1RC1RD_0LA---_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6471_07 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_1LF0LE_---0LD_0LA0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_1RF0RE_---0RD_0RA0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6471_08 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_1LF0LE_---1LD_0LA0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_1RF0RE_---1RD_0RA0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6471_09 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_1LF0RE_1LB1LC_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_1RF0LE_1RB1RC_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6471_10 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RF_1LF0LE_---0LD_1RB0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LF_1RF0RE_---0RD_1LB0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6471_11 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1RC_0LB1LE_1RA0LD_0LA0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD1LC_0RB1RE_1LA0RD_0RA0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6471_12 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1RC_0LB1LE_1RA0LD_1LB0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD1LC_0RB1RE_1LA0RD_1RB0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6471_13 : ~halts (TM_from_str "1RB0RF_1RC1RA_0RD0LC_0LE0LC_1LF---_1RG1LD_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6471_14 : ~halts (TM_from_str "1RB0RF_1RC1RA_0RD0RG_0LE0LE_1LA0LF_1LC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
