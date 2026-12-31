(* SBC7_18152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18152_00 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_1LC1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18152_01 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_1LC1LC_1RF0RD_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18152_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LG1RD_0RE0LC_1LF1RG_0LA---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18152_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LB_0RB1RE_0RF1RC_---0RG_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18152_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0LB_1LA0LB_1RF1RG_0RB0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18152_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0LB_1LA0LB_1RF1RG_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18152_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA1RD_0LB1LE_1RF0LB_0RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18152_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE0LD_0RB0LG_1RA0RB_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18152_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE0LD_0RC---_1LA0LB_1RG1RG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18152_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF0LD_0RE0RB_0LB---_0LB0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18152_10 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LF_0RG1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18152_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA0LD_1LA0RC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18152_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RC_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_18152_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RF_0RF0LF_0LF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18152_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LD_0RB1LA_1RG0RF_---0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
