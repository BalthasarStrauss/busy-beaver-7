(* SBC7_477.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 477) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_00 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_477_01 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_1RE1LF_1LD1RE_1LG0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_1LE1RF_1RD1LE_1RG0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_02 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_03 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_477_04 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LE_0LB0RE_1LF0RG_1LC0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1LD0RE_0RB0LE_1RF0LG_1RC0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_477_05 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0RC_1LE0LG_1RD0LF_1LD1LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1LD0LC_1RE0RG_1LD0RF_1RD1RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_06 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_477_07 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=011001 d1a=- *)
Lemma sbc7_477_08 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RG_1LE1LF_0LG0LB_1RF0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_477_09 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RG_1LE1RC_0LF0RF_1RA0LD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_477_10 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RG_1LE1RD_0LF0RF_1RA0LD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_11 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0LA_0RE0LG_1RF0LC_1LD0RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD0RA_0LE0RG_1LF0RC_1RD0LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_12 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0LA_0RE0LG_1RF0LC_1LD0RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD0RA_0LE0RG_1LF0RC_1RD0LC_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_477_13 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0RE_1RE1LE_0LB1RF_0RE0RG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_477_14 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RG1RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
