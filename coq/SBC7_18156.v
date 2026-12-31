(* SBC7_18156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18156_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_1LA0LD_1RF1LF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18156_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_1LA0LD_1RF1LG_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18156_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RF_1LA1RD_1LB---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18156_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD---_1LA0LD_1RF1LG_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18156_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LE_1LC0LD_0RA0RF_1RG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18156_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LE_1LC1LE_0RA0RF_1RG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18156_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LE_1LC1LE_0RA0RF_1RG---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18156_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1LB_1LA1LD_1RF1RA_---0RG_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18156_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD---_1LE0RG_1RF0LF_0LA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18156_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RC_1LB1RG_---1LF_1RE1LA_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18156_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD1LE_1LB---_0RA0LF_0LG0RE_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18156_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LE_1LA0LE_1LA1RG_0LA---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18156_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RA_0LE---_0LG1LB_1RG1RG_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18156_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RA_0LE---_1LG1LB_1LE1RG_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18156_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RE_1LC1RF_0RG0LF_0LE1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
