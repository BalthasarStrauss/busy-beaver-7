(* SBC7_19277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19277_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD---_1LE0RC_0LF0LD_1RA1RD_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19277_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RE1LC_0RA0RB_---0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1;1] [0] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19277_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE1LE_1LB0LE_0RC0LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19277_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19277_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19277_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19277_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19277_07 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0LE_1LC0RF_1LC0LE_1RA1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19277_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_0LC0RE_0LF1LD_0RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19277_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_0LC0RE_0LF1LD_0RA0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19277_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_0LC0RE_1RB1LD_0RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19277_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_0LC0RE_1RB1LD_0RA0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19277_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_0LC1RE_0LA1LF_0RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19277_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LC_0LC1RE_0LA1LF_0RA0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19277_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LE_0LC---_1RA1LF_0RA0LC_0LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
