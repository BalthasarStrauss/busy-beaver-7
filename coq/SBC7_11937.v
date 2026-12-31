(* SBC7_11937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11937_00 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0RG_1RE1RC_0LA1LF_0LE1LB_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11937_01 : ~halts (TM_from_str "1RB1RF_0RC---_0RD1RB_1RE1RA_1LF1LF_0LG1LF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11937_02 : ~halts (TM_from_str "1RB1RF_0RC---_1LB0LD_1LE1RB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11937_03 : ~halts (TM_from_str "1RB1RF_0RC---_1LB1RD_1LE0RB_1LG0LF_0LD0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11937_04 : ~halts (TM_from_str "1RB1RF_0RC---_1LB1RD_1LE0RB_1RG0LF_0LD0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11937_05 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LC_0LE1LD_1RE1RF_0RC0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11937_06 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LC_0LE1LD_1RG1RF_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11937_07 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LD_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11937_08 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LD_1LE1RB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11937_09 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LD_1LE1RB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_11937_10 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_0LE1LC_1RF0LF_0RG0LD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_0RE1RC_1LF0RF_0LG0RD_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111100 d1a=1111 *)
Lemma sbc7_11937_11 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE0RD_0LA0LB_0LG0RF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE0LD_0RA0RB_0RG0LF_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111001 d1a=111 *)
Lemma sbc7_11937_12 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE0RD_0LA1LD_0LG0RF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE0LD_0RA1RD_0RG0LF_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11937_13 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RB_0LD1LE_1RA1LE_0RG0RA_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11937_14 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE1LG_0RF1LC_0LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE1RG_0LF1RC_0RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.
