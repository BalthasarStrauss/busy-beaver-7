(* SBC7_18391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18391_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LC_0RB1RB_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18391_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0LC_0RB1RC_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18391_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0RE0LC_0RB1LB_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18391_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RE_0LE0RA_1RF1LD_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18391_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RE_0LE0RB_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18391_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1LC0RA_1RA0LF_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18391_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1LE1RA_0RA1LA_1LC1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18391_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE1RF_0LF0RB_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=100110 d1a=- *)
Lemma sbc7_18391_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LA_1LE0RF_1LF0LE_1RA1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18391_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LB_0LE0RD_0RF---_1LA0RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_18391_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LD_1LE0LB_1RF1RE_0RA1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18391_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LF_0LE0RD_0RF---_1LA0RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18391_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1RB_1RE1LA_1RF0RA_1RB---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18391_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_1RE0RG_1LA0RC_0RF0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18391_14 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LA1RD_1LA1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
