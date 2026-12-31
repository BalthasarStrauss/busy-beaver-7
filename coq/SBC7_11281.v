(* SBC7_11281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11281_00 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RG_0LE---_1LF0LE_0LA0RB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11281_01 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RG_0LE---_1LF0LE_0LA0RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_11281_02 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RG_1LE0LD_1LF0LD_1RC---_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_11281_03 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RE_1RE---_1RA1LF_0LA0LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11281_04 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_0LE1RA_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11281_05 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RF_0LE1RA_1RD0LF_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11281_06 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD---_0LE0RF_1LF0LE_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11281_07 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD---_0LE0RF_1LF0LE_1RG1LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_11281_08 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11281_09 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_11281_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11281_11 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11281_12 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LA0LE_1LC1LF_0LD---_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11281_13 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LE0LB_1RC0LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11281_14 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0RG_1LE1RD_1RC0LF_0LD0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
