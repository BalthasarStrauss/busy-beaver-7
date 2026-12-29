(* SBC7_6163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6163_00 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RF1LD_1RD0LE_1LD0LC_1RA1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_6163_01 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LB_1LE1RG_1RA1LC_0RD1RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6163_02 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LB_1LE1RG_1RA1LC_1RD1RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_6163_03 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0RE_1LE0LG_1RA1LC_1RG0RF_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_6163_04 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LE_1LE0LD_1RA0LF_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RE_1RE0RD_1LA0RF_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6163_05 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RF_0LE1LD_1RE1RC_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6163_06 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RG_1LE1LG_0LF1LE_1RB0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1LG_1RE1RG_0RF1RE_1LB0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6163_07 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LG_1LE1RF_0LF0LA_1RC1LE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6163_08 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RE_0LG0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6163_09 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RE_1RE0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6163_10 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RF_0LG0LE_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6163_11 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RF_0LG0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6163_12 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RF_0LG0RE_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6163_13 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1LE1RA_0LF1RF_1RE0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6163_14 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RB_1RE1RA_0LA0LF_1LD1LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
