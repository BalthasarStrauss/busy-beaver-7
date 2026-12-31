(* SBC7_9569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9569_00 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_0LE0LA_0RB0LA_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9569_01 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_0LE0LA_0RB0LA_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9569_02 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_0LE1RA_0RB0LA_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9569_03 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_0LE1RA_0RB0LA_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_9569_04 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RF_1RG1RA_---0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_9569_05 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD---_1LA0RF_1LD0RB_1RG1RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9569_06 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RC_1LE0RB_1LA0LF_1LG0LD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9569_07 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LE0RB_0LG0LA_0LB---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9569_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LE0RB_1LG0LA_0LB---_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9569_09 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LE0RB_1LG0LA_0LB---_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9569_10 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RG_1LE0RB_0LF0LB_1LG---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9569_11 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9569_12 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9569_13 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LG0LF_---1LG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9569_14 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_1LA0LF_---1LG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
