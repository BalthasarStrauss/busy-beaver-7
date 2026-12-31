(* SBC7_13223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0LE_0RC1RF_1LE0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13223_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_---1RF_1LF0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13223_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LC1RF_0RG---_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13223_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0LG0RF_0RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RF1LE_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG0RF_0LE---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13223_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_0RG1RF_0LD---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1LG1RF_0LD---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13223_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA0RE_1RB0RF_0RG---_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1LE_---0RF_0RC1LG_1RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1LE_---1RF_0LG0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_---0LF_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13223_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_---1LF_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RA_0LA1RE_1LF0RF_0LE0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13223_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA---_0RF1RB_0LG1RF_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
