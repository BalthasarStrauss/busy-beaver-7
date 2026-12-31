(* SBC7_18394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18394_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_0RB0RF_---1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18394_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_1RB0RF_0RB1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18394_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_1RB0RF_0RB1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18394_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_1RB0RF_0RB1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE0RG_0RA0RD_0LA---_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE0RG_0RA0RD_0LG---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RF_0RA0RD_1LG0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RG_1RE---_0RA0RF_1RE0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0LC1RE_---0RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1LC1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1LE1RF_---1RC_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RG0RF_---0RD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18394_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RC1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18394_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RE1RF_---1LC_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18394_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RE1RG_---1RF_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
