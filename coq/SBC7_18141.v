(* SBC7_18141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18141_00 : ~halts (TM_from_str "1RB0LC_1LA---_0LD1LC_1RD1RE_1RA0RF_1RG0RG_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18141_01 : ~halts (TM_from_str "1RB0LC_1LA---_0LD1LE_1RA1RG_1LF0LC_1RD0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18141_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18141_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_18141_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1RE0RC_1RA0RD_0RA1LG_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D E [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18141_05 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RC1RD_0RB0RF_0LC1LE_0RA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18141_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LE_0RF1RA_0LC1LD_1RG1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18141_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE0LG_1RB0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18141_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RA_1RB0RF_0RG---_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18141_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RA_1RB0RF_0RG---_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18141_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RE_1RB0RF_0RG---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18141_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1RB0RF_0RB---_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18141_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1RB0RF_0RB---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18141_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_1RE1RC_1RB0RF_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18141_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LC_1RE1RB_1RB0RF_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
