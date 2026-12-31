(* SBC7_18265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_00 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RF_0RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_01 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_---0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_02 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_---1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_03 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_---1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18265_04 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_0LB1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18265_05 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_0LD1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_06 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_0LE0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_07 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_0RB1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_08 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_0RC0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_09 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_0RC1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_10 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_1LB0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18265_11 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_1LB1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18265_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_1LD1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18265_13 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_1LE0LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18265_14 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RF_0LC0RG_1LG1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
