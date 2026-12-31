(* SBC7_14678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14678_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1LD_0RD0LB_0RA1RF_0LF0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14678_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1LD_0RD0LB_0RA1RF_1LF0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14678_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1RD_1RG1LE_0RA0LF_0LD1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14678_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1RD_1RG1LE_0RA0LF_0LD1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14678_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1RD_1RG1LE_0RA0LF_0LD1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14678_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LF0RD_---0RE_1LC1RA_1LG0LB_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [0;1] [1] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14678_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LF0RD_---0RE_1LC1RA_1LG0LE_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14678_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LF1LD_1LA0RG_1RC0RB_---1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14678_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LF1LD_1LA0RG_1RC0RB_---1RA_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14678_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LF1LD_1LA0RG_1RC0RB_---1RG_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14678_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LG1LD_1LA0RF_0RF0RB_1RA0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_14678_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LG1RD_---1LE_0RA0LF_1LB1LC_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_14678_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE---_1RC1LF_0LG0RF_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_14678_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE---_1RC1LF_0LG0RF_0LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_14678_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE---_1RC1LF_0LG0RF_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.
