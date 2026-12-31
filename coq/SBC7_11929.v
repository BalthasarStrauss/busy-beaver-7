(* SBC7_11929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11929_00 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RF0LD_1LE0LG_1LC---_1LA0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11929_01 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RF0LD_1RE0LG_1LF0RF_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11929_02 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RF0LD_1RE1RE_1LF0RF_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11929_03 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LB_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11929_04 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LB_1LE1RB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11929_05 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LB_1LE1RB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11929_06 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LC_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11929_07 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LC_1LE1RB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11929_08 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LC_1LE1RB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11929_09 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_0LE1LD_1RE1RF_1RC0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11929_10 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_0LE1LD_1RG1RF_1RC0RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11929_11 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11929_12 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_1LE1RB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11929_13 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_1LE1RB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11929_14 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LF_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
