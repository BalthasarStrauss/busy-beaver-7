(* SBC7_20315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20315_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA0LD_0LE1LA_1LC0RG_0RA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20315_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA1LD_0RD0LE_1LB0RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20315_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LA1LG_1RA0LB_0RB---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20315_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LA1LG_1RA0LB_0RB---_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20315_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LB_0RB---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20315_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LB_0RB---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20315_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LB_0RB---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20315_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LB_0RB---_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20315_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LD_0RB---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20315_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LD_0RB---_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20315_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA0LD_0RB---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20315_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA1LG_0RB---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20315_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1LC1LG_1RA1LG_0RB---_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20315_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LE1LC_1RA0LG_1RB---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20315_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LE1LC_1RA0LG_1RB---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
