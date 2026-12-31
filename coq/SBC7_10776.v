(* SBC7_10776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10776_00 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RA_1RB0LF_0RG1LF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10776_01 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RA_1RB0LF_0RG1LF_0LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10776_02 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RA_1RB0LF_1LG0LD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10776_03 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RA_1RB0LF_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10776_04 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RA_1RB0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10776_05 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RE_0RB0LF_1LG0LD_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10776_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD---_1LE0RF_1RB0LF_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_10776_07 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0LD_1LE1RA_---0LF_1LG1LB_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10776_08 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0LG_1LE0RA_1RB0LF_1RC1LF_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10776_09 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0LG_1LE0RE_0RB0LF_1LA0LD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=1 *)
Lemma sbc7_10776_10 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0LG_1LE1RA_---0LF_1LC1LB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10776_11 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD0RF_1LE1LF_1RG0LD_0LC0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10776_12 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RA_---0LF_0RG1LF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10776_13 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RF_---0LF_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10776_14 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RF_1LA0LE_0RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
