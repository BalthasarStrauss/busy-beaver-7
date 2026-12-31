(* SBC7_9635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9635_00 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9635_01 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_02 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LA0LA_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_03 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LA0LD_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_04 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LA0LE_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_05 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LA0RA_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_06 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LA0RE_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_07 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LE0LA_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_08 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LE0LE_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_09 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LE0RA_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9635_10 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1RF_0LE0RE_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_9635_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB0LA_1RE0RG_1LF0RB_1LA0LA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9635_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB0RB_1LE---_1RF0LE_1RG0LA_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9635_13 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB0RG_1LE---_1RF0LE_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9635_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LB0RG_1LE---_1RF0LE_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
