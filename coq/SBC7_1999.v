(* SBC7_1999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1999_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE1RD_1RB0RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE1LD_1LB0LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1999_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LF_1RE1RE_1RB0RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RF_1LE1LE_1LB0LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1999_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LG_1RE---_0RF0RD_0LA1LA_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RG_1LE---_0LF0LD_0RA1RA_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1999_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LG_1RE---_0RF0RD_0LA1LD_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RG_1LE---_0LF0LD_0RA1RD_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1999_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LF_1RE0LF_1RB0RG_1LC0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RF_1LE0RF_1LB0LG_1RC0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_1999_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LG_0RE1RD_0RF0LC_1LF1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB1RG_0LE1LD_0LF0RC_1RF1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1999_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD---_1LE0RC_1RF1RG_1RB0RG_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1999_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1RG_1LE1LF_0RF0LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD1LG_1RE1RF_0LF0RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1999_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1RG_1RE1LF_0RF0LB_1LC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD1LG_1LE1RF_0LF0RB_1RC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1999_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD1RG_1RE1LF_0RF0LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD1LG_1LE1RF_0LF0RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1999_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1999_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA---_1LE0LC_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA---_1RE0RC_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1999_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA---_1LE1LC_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA---_1RE1RC_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1999_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA---_1LE1RB_1RF1LG_1LE1RF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA---_1RE1LB_1LF1RG_1RE1LF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1999_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
