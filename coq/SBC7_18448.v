(* SBC7_18448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18448_00 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RC1RD_1LA0RE_0RA0RF_1RE1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18448_01 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RC1RD_1LA1LE_1RG1RF_---0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18448_02 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RE1RD_1LA---_1RF0RG_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18448_03 : ~halts (TM_from_str "1RB0LD_0LC1LC_1LE0LD_1LB1RG_1RF---_0RG1RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18448_04 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RD_0RE1LC_1LC1RA_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18448_05 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RD1RD_0RE1LF_1LC1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18448_06 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RD1RD_0RE1LF_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18448_07 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RD_1RE1LF_1RC0RE_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18448_08 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA0RD_1RE1LF_1RC0RG_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18448_09 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RE1RD_1LA1RB_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18448_10 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RE1RD_1LA1RD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18448_11 : ~halts (TM_from_str "1RB0LD_0LC1RD_0LF0RD_1RE0RG_1RC0LC_1LA1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18448_12 : ~halts (TM_from_str "1RB0LD_0LC1RD_0LG0RD_0RE0LC_1RF---_1RC0LC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18448_13 : ~halts (TM_from_str "1RB0LD_0LC1RD_0RF1RD_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18448_14 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LA0RD_1RE0LF_1RC0RG_0RB1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
