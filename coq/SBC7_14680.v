(* SBC7_14680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0LF_1RC0RB_---1RG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_0RF0RB_0RG0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14680_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_1RC0RB_0LG0LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA0RF_1RC0RB_1LG0LF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA1RF_1RC0RB_---0LG_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14680_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1LD_1LA1RF_1RC0RB_---0LG_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14680_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
