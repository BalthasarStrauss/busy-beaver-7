(* SBC7_6354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_6354_00 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RE1LA_0LC1LB_0RG0RA_---1RE_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1LE1RA_0RC1RB_0LG0LA_---1LE_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6354_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1LA0LG_0LC1RA_1LF1RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1RA0RG_0RC1LA_1RF1LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6354_02 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1LA0LG_0LC1RA_1RA1RA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1RA0RG_0RC1LA_1LA1LA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6354_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_---1LD_0LE0RC_0LF1LD_1RF1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6354_04 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1LA0RF_1LG1RA_1RA0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_1RA0LF_1RG1LA_1LA0RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6354_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1LA0RF_1LG1RD_1RA0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_1RA0LF_1RG1LD_1LA0RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6354_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LE0RD_---1LC_0LF1LC_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6354_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LF1RD_---0LE_1RG0LC_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RF1LD_---0RE_1LG0RC_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_6354_08 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LG0LD_1LA---_0RA1RA_1RG0LB_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6354_09 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RA1RD_1LB1LB_0LD0LG_1LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0LA1LD_1RB1RB_0RD0RG_1RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6354_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA0LD_0LC---_0LA1RA_0RG1LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA0RD_0RC---_0RA1LA_0LG1RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6354_11 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA0LD_0LC---_0LA1RA_0RG1LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA0RD_0RC---_0RA1LA_0LG1RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6354_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA1LD_1RB1LE_1LG0RA_---1RA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA1RD_1LB1RE_1RG0LA_---1LA_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6354_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA1LD_1RD1LE_1LG0RA_---1RA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA1RD_1LD1RE_1RG0LA_---1LA_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6354_14 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD0LC_1LA0LE_0LA1RE_1RG---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD0RC_1RA0RE_0RA1LE_1LG---_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
