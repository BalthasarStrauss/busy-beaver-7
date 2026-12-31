(* SBC7_18500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18500_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---0LE_1LA1RE_0RG0LE_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18500_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA0LE_1LF1LA_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18500_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA0LE_1LF1LA_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18500_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA0LE_1LF1LA_0RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18500_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LA1LE_1LA0RA_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001110 d1a=- *)
Lemma sbc7_18500_05 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_---0LE_0LC1LF_0LE0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18500_06 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RG_1RF0LE_0LD1LA_0LE---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_18500_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RE_0LE1RD_1RG0LF_1LD1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18500_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_1RE1LG_0LF---_0RB0LG_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011110 d1a=- *)
Lemma sbc7_18500_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD1LA_1LE0RA_0LF---_0RA0LG_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1101 d1a=11 *)
Lemma sbc7_18500_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LG1LE_1LF0LC_1RF0RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18500_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1LF0LC_0RB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18500_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1LF0LC_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18500_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1LF0LC_0RB1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18500_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1LF1LG_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.
