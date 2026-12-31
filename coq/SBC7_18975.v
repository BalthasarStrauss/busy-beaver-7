(* SBC7_18975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LA1RE_1RB1RG_1LC0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LA1RE_1RB1RG_1LC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LE1RE_1RB1RG_0LA0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LE1RE_1RB1RG_0LA1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LE1RE_1RB1RG_1LC0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LE1RE_1RB1RG_1LC0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18975_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LB_0LE1RE_1RB1RG_1LC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18975_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_0RE1LA_0LB1RE_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18975_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18975_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD0RA_0RB1LE_---0LF_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18975_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_1LC1RB_---1RA_0LE1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18975_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RE0LD_1LC1RB_---1RA_1RB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18975_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RF0LD_0RE1RG_0LB0RA_0LA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18975_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_---0LD_0LE1RF_1RA1LD_0RB1LC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18975_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LF0RA_1RE---_0RB1LC_1RC0LG_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
