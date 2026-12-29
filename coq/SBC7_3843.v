(* SBC7_3843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3843_00 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB1RE_0RD1LA_0RE0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB1LE_0LD1RA_0LE0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3843_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB1RE_0RD1LA_0RE0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB1LE_0LD1RA_0LE0RB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3843_02 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1RD_0RB1RE_1LA---_1LG1LA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3843_03 : ~halts (TM_from_str "1RB0LF_0RC---_0LC0RD_1RE0LG_1LA1RC_1LD1LB_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RC0LD_1LE0RG_1RA1LC_1RD1RB_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3843_04 : ~halts (TM_from_str "1RB0LF_0RC---_0LC1RD_0RE0LA_1LF0RF_0LG1LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RC1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3843_05 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0LB_1RE0LG_1LA0LG_1RD1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0RB_1LE0RG_1RA0RG_1LD1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3843_06 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RE_1RE1LC_0RF1LF_1RG1RB_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_3843_07 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RA_1LG0LA_1LE1RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LF_1RE0LA_1RG0RA_1RE1LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_3843_08 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RA_1LG0LA_1LE1RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LF_1RE0LA_1RG0RA_1RE1LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3843_09 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RA_1LG1RC_1LE1RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LF_1RE0LA_1RG1LC_1RE1LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3843_10 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RG_1RC0LD_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3843_11 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RG_1RC0RF_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3843_12 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RG_1RC1RF_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3843_13 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE0RG_1RE0RF_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3843_14 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE1RG_1RC0LD_1RG1LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
