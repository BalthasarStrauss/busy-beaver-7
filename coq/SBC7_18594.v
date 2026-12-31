(* SBC7_18594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18594_00 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RF_0LA---_0RC0RG_1RB1RD_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18594_01 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RF_0LA---_0RC0RG_1RB1RD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18594_02 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD---_1LA0LE_1LD0RF_1RG1RF_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18594_03 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_0LA1LD_0RF0RG_1LD---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_04 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA---_0RF0LG_1LD1RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_05 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA---_0RF1LG_1LD1RA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_06 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA---_0RF1LG_1LG1RA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_07 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_08 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_09 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_10 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LE---_0RG1LF_0LA0RC_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18594_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_1LB---_0RF1LG_1LG1RA_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18594_12 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RG_0LA---_0RF0LG_1LD1RA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_18594_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RG_1RE0LE_1LA---_1RC1LB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18594_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0LF_0LA0RB_0RC1LD_0RG0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
