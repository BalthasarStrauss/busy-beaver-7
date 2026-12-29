(* SBC7_2557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2557_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RE_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_2557_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE0RA_1LG0LA_1LE1RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LF_1RE0LA_1RG0RA_1RE1LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_2557_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE0RA_1LG0LA_1LE1RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LF_1RE0LA_1RG0RA_1RE1LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2557_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE0RE_0LA0RF_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2557_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE0RE_0LA1LB_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2557_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE0RG_1LG1LF_0RA1RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2557_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE0RG_1RG1LF_0RA1RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2557_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE1RB_0LA0RF_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2557_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RF_1LE1RB_0LA1LB_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_2557_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RA_1LF1RE_0LA0LE_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LG_1RE0LA_1RF1LE_0RA0RE_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2557_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RF_1LF0LB_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2557_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RF_1RF0LB_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2557_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RF_1RF0LD_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_2557_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE1RF_0LF0RA_1RG0RC_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2557_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE1RF_0LF0RA_1RG1LE_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.
