(* SBC7_9552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9552_00 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RB1LD_1RE1LA_1LF0LA_1RG---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9552_01 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD1RC_1LA0RA_1LG1LF_---0LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD1LC_1RA0LA_1RG1RF_---0RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9552_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD1RC_1LA0RC_1LG1LF_---0LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD1LC_1RA0LC_1RG1RF_---0RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9552_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1LD_1RA0LB_---0LB_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9552_04 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1LD_1RA0LB_---1RC_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_9552_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1RD_---1LA_1RA0LB_1RB0RF_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9552_06 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0LF_0RE0RD_1LF0RG_0LG0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0RD0RF_0LE0LD_1RF0LG_0RG0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9552_07 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0LF_0RE0RD_1LF0RG_0LG0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0RD0RF_0LE0LD_1RF0LG_0RG0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9552_08 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LD_1RA0LC_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9552_09 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LG_1LG0LA_1LF1RG_0LA0LB_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0RD1RG_1RG0RA_1RF1LG_0RA0RB_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9552_10 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1RF_0RB0LA_0LA1LE_0RC0RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9552_11 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LB0RB_1RF1LE_1LG1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9552_12 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LE0RB_1RF1LE_1LG1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9552_13 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LE1RG_0LF0LF_1LC0LD_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9552_14 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LE1RG_0LF0RA_1LC0LD_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
