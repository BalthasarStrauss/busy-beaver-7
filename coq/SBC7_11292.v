(* SBC7_11292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11292_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0RG_1RB0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11292_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0RG_1RB0LF_0RC1LD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11292_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11292_03 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_1LE---_1RF1RF_0LA0LG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11292_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RE_0LE1LD_1LA0RF_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RG_0LE0RG_1LD1LF_0LA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RG_0LE0RG_1RC1LF_0LA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD---_1LE0RE_1RG0LF_0LA0LD_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD---_1LE0RF_0LA0LE_1RG1RC_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD---_1LE0RF_0LA0LE_1RG1RC_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0LB_1LE0RF_0LA0LE_1RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0LB_1LE0RF_0LA0LE_1RC1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11292_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0LB_1LE0RF_0LA0LE_1RC1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11292_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD0RA_0LE1LD_1LG0LF_1LD---_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11292_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1RD1RA_0LE1RE_0RG1LF_0LA0LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
