(* SBC7_11939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11939_00 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC1RD_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11939_01 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC1RD_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11939_02 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_0LE0RF_1RB0LF_0RC1RD_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11939_03 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RG_0LE0RF_1RF0LF_0RC1RD_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11939_04 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LB_1LE0RB_1LG0LF_0LD0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11939_05 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LB_1LE0RB_1RG0LF_0LD0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11939_06 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LD_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11939_07 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LD_1LE1RB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11939_08 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LD_1LE1RB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11939_09 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LG_1LE0RE_0RF1RA_1LC0RC_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_11939_10 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RD_1LE0RC_0LF0RA_0LG1RB_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_11939_11 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RE_1LE0RA_1RF0LF_0LG0RB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_11939_12 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RF_1LE0RA_1RF0LF_0LG0RB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_11939_13 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RG_0LE0RA_1RF1LF_1RC1LE_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11939_14 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LE_0RE0LG_1LF0RF_0LC0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RE_0LE0RG_1RF0LF_0RC0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
