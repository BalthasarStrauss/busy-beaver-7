(* SBC7_1230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1230_00 : ~halts (TM_from_str "1RB0LB_0RC---_0LD---_0LE1RG_1RG1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_0RD---_0RE1LG_1LG1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1230_01 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0LD_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1230_02 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RD_1LE1RG_1RD1LF_0LD1LE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1230_03 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RE_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1230_04 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RF_1LE0RE_0LA0RF_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1230_05 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RF_1LE0RG_1LG1LF_0RA1RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1230_06 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RF_1LE0RG_1RG1LF_0RA1RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1230_07 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RF_1LE1RB_0LA0RF_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1230_08 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RF_1LE1RB_0LA1LB_1RG0RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1230_09 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RG_1LE0RF_1LF0LB_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1230_10 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RG_1LE0RF_1RF0LB_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1230_11 : ~halts (TM_from_str "1RB0LB_0RC---_0LD0RG_1LE0RF_1RF0LD_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1230_12 : ~halts (TM_from_str "1RB0LB_0RC---_0LD1LE_1LE1RF_1RD1LC_0LF1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1230_13 : ~halts (TM_from_str "1RB0LB_0RC---_0LD1LE_1LE1RF_1RD1LC_0RA1RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1230_14 : ~halts (TM_from_str "1RB0LB_0RC---_0LD1LG_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
