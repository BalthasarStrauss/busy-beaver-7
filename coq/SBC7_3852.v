(* SBC7_3852.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3852) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3852_00 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RB_1RE1RA_1LF1LF_0LG1LF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3852_01 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RD_1LE0LA_0LF1RA_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LD_1RE0RA_0RF1LA_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3852_02 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1LD1LE_0LA0RC_0LG0LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1RD1RE_0RA0LC_0RG0RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3852_03 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1LD1LE_0LA0RC_1LG0LB_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1RD1RE_0RA0LC_1RG0RB_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3852_04 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1LE0LA_0LF---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1RE0RA_0RF---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3852_05 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1LE0LA_0LF0LA_1LG0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1RE0RA_0RF0RA_1RG0LA_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3852_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RC0RE_0LA1LF_0LG0LA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LC0LE_0RA1RF_0RG0RA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3852_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_0RC0RE_0LA1LF_0LG0LC_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RC1LD_0LC0LE_0RA1RF_0RG0RC_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3852_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1RD_1RF1LE_0LD0RF_0RA0LG_1LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3852_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LG_1RE0LB_1LA0RD_1LC0LB_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RG_1LE0RB_1RA0LD_1RC0RB_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3852_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LG_1RE0LB_1LA0RD_1LC1LD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RG_1LE0RB_1RA0LD_1RC1RD_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3852_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LG_1RE0LC_1LD1RF_1LD0RA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3852_12 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LG_1RE1LD_1LA0RD_1LC0LB_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RG_1LE1RD_1RA0LD_1RC0RB_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3852_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RA_0RD1RE_1LA0RC_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LA_0LD1LE_1RA0LC_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3852_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RA_0RD1RE_1LA0RC_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LA_0LD1LE_1RA0LC_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
