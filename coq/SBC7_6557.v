(* SBC7_6557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6557_00 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1LC0RF_1LC1RD_1RA1RE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6557_01 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1LC0RF_1LC1RE_1RA0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6557_02 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1LC0RF_1LC1RE_1RA1RD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6557_03 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1LC0RF_1LC1RE_1RA1RE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6557_04 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1RE1LA_1LF0RC_1RG0LF_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6557_05 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1RE1RA_0LF1RA_0LC1LF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6557_06 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1RE1RA_0LF1RA_0LC1LF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6557_07 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1RE1RF_0LF1RA_0LC1LF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6557_08 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1RE1RG_0LF1RA_0LC1LF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6557_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_0LE0RE_1RA1RF_1LC0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6557_10 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_0LE0RE_1RA1RF_1LC1RF_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6557_11 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_1LD0RE_1RA1RF_1LC1RF_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6557_12 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LF_1RE1RG_0LF0RA_0LA0RG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6557_13 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LG_1LE0RA_0LF0RF_1RA1LG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6557_14 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LG_1LE0RA_0LF0RF_1RA1LG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
