(* SBC7_798.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 798) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_798_00 : ~halts (TM_from_str "1RB---_1LC1LC_0LE1LD_1RC0LC_1RE1RF_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_798_01 : ~halts (TM_from_str "1RB---_1LC1LC_0LG0LD_1RE0RF_0RD1LB_1LC0RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RG0RD_1LE0LF_0LD1RB_1RC0LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_798_02 : ~halts (TM_from_str "1RB---_1LC1LC_0LG0LD_1RE0RF_0RD1LF_1LC0RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RG0RD_1LE0LF_0LD1RF_1RC0LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_798_03 : ~halts (TM_from_str "1RB---_1LC1LC_0LG0RD_1LE0RE_0LF1LA_1RG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RG0LD_1RE0LE_0RF1RA_1LG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_798_04 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_798_05 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_798_06 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_798_07 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_798_08 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_798_09 : ~halts (TM_from_str "1RB---_1LC1LC_0RE0RD_0LB1RC_1LF1LA_0LG0LF_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0LE0LD_0RB1LC_1RF1RA_0RG0RF_1LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_798_10 : ~halts (TM_from_str "1RB---_1LC1LC_0RF1LD_0LE0LC_1RF1RA_1RG0RG_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_798_11 : ~halts (TM_from_str "1RB---_1LC1LC_1LA0LD_0LE1LC_1RE1RF_0RG0RA_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_798_12 : ~halts (TM_from_str "1RB---_1LC1LC_1LA1LD_0RE1LF_0RC1RE_0LB0LG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_1RA1RD_0LE1RF_0LC1LE_0RB0RG_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_798_13 : ~halts (TM_from_str "1RB---_1LC1LC_1LA1LD_0RE1LF_0RC1RE_0LB0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_1RA1RD_0LE1RF_0LC1LE_0RB0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_798_14 : ~halts (TM_from_str "1RB---_1LC1LC_1LD0LC_1RE0RG_0RB0RF_1RD1RA_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
