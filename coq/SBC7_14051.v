(* SBC7_14051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14051_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_---1LD_0RA0RG_1LA1RE_1LB1RD_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14051_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_---1LD_0RA0RG_1LA1RE_1LB1RD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14051_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_---1LD_0RA0RG_1LA1RE_1LB1RD_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB0LE_0RG1RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_0RG1RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14051_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG0RC_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14051_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG0RC_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14051_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG1RC_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14051_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LG_0RG1RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG0LA_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG0LE_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG1RB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14051_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1RC_0RG1RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
