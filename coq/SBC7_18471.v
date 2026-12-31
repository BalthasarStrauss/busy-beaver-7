(* SBC7_18471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18471_00 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18471_01 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18471_02 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18471_03 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0LF_0RG0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18471_04 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RE1LC_0RB1LF_---0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18471_05 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LD1RA_1RE1LC_0RB1LF_0RB0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18471_06 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE0RD_0RF0LC_1LA1RE_1RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18471_07 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE0RD_0RF0LC_1LA1RE_1RG---_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18471_08 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LF0RD_1RG0RE_0LC---_1LA1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18471_09 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1RC_0RF0LE_0LC0RD_1RG---_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18471_10 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1RC_1RG0RE_0LF---_0LC0RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18471_11 : ~halts (TM_from_str "1RB0LD_1LC1RD_1RD0LB_1LC1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18471_12 : ~halts (TM_from_str "1RB0LD_1LC1RD_1RD0LB_1LC1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18471_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0LD_1LA1RB_1LB1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18471_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0LD_1LA1RB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
