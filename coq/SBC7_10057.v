(* SBC7_10057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10057_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1LE1RC_0LA1RC_0LG0LB_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LE_1RE1LC_0RA1LC_0RG0RB_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_10057_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1RE1RA_0LA0LA_0LE1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_10057_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1RE1RA_0LA0LC_0LE1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_10057_03 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1RE1RA_0LA0RF_0LE1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10057_04 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA0LA_0LE0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10057_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA0LA_0LE0LC_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10057_06 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA0LG_0LE0LC_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10057_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA0LG_0LE0LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_10057_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA1LC_0LE0LC_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10057_09 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LD_0LA0RE_1RG1LD_0LG0LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RD_0RA0LE_1LG1RD_0RG0RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10057_10 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LD_0LA0RE_1RG1LD_0LG1LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RD_0RA0LE_1LG1RD_0RG1RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10057_11 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LD_1RG1RE_0RF1LF_0RG0LC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10057_12 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10057_13 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10057_14 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
