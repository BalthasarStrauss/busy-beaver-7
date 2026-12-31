(* SBC7_11445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LD_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LD_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LD_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LF_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LF_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE---_1RC0LF_1LE1LF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11445_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE0RF_0LA0LD_0LD---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11445_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE0RF_0LA0LD_0LD---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11445_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE0RF_0LA0LD_0LD---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_11445_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE1LF_1RC0LD_0LA---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_11445_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE1LF_1RC0LD_0LA---_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_11445_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE1LF_1RC0LD_0LA---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_11445_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE1LF_1RC0LD_0LA---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE1LF_1RC0LD_1LE---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11445_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA0RA_1LE1LF_1RC0LD_1LE---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
