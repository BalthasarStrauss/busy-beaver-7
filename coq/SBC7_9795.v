(* SBC7_9795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_00 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LA_0LA0RB_1RG0LB_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_01 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LA0LB_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_02 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LA0LB_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LA0LB_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_04 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LA0LB_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_05 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LA1RD_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_06 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LG0LB_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_07 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LG1RD_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_08 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0RG0LB_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0RG1RD_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9795_10 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0RF_0LA0RE_1LE0LB_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9795_11 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0RF_0LA0RE_1LE0LB_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9795_12 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0RF_0LA0RE_1LE0LB_1LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9795_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE1LA_0LA0RB_0LA1LB_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9795_14 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE1LA_0LA0RB_0LA1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
