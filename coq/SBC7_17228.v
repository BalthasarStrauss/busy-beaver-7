(* SBC7_17228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17228_00 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD---_0LE1LA_0LB1LE_0RA0RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17228_01 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB---_1RA1LE_0LF0LD_1RG0RE_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17228_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_1RA1LE_0LF0LD_1RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17228_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1LE_0RE0LC_1LG0RF_0LD0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17228_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RB_0RE0RC_1RF0LG_1LE---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17228_05 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD0RB_0RE0RC_1RF0LG_1LE---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17228_06 : ~halts (TM_from_str "1RB1RF_1RC1RE_0LD---_1LA0RE_1RD1RG_0RG1LF_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17228_07 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0RA_0LF0LE_1RA1LD_1RC1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17228_08 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0RB_1LA0LC_0LD0RC_0LG1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17228_09 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RC_1RB0LC_1RA1RG_---0RE_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17228_10 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD1RE_0LA1LD_1RB0LC_0RE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17228_11 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0RG_1LA0LE_---0LC_0LE0RA_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17228_12 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD1RG_1LE0RA_1LB1LD_0RD0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17228_13 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17228_14 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
