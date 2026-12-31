(* SBC7_13894.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13894) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_00 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RF_0RC1RD_0RE1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_01 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RF_0RC1RD_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_02 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RF_0RC1RD_0RG1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RG_0RC1RD_---1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RG_0RC1RD_---1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RG_0RC1RD_0LD1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA0RG_0RC1RD_1LD1RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13894_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RD_0RC1LF_0RD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13894_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RD_0RC1LG_0RE0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RD_0RC1RF_0LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13894_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RD_0RC1RG_0RE0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RF_0RC1RD_0RG0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13894_12 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RG_0RC1LD_0RD1RF_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13894_13 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RG_0RC1RC_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13894_14 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA1RG_0RC1RD_0RE1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
