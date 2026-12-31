(* SBC7_14472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_14472_00 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE1RE_0LG0LF_1RA1LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14472_01 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE1RE_1RB0LF_1RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14472_02 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1LE_0RC0RE_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14472_03 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1LE_0RC0RE_1LF0LG_1RA0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14472_04 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1LE_0RC0RE_1LF1LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14472_05 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1LF_1LE0RF_1RA0LC_1LE0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14472_06 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1RE_0LE---_1RB0LF_0RC1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14472_07 : ~halts (TM_from_str "1RB0RA_0RC0RD_1RD0LE_1LC0LA_1LF---_1LC1LG_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01010 d1=01110 d1a=- *)
Lemma sbc7_14472_08 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0RF_0LE---_0RF0LF_1RA1LG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [0] [0;1;0] [0] [0;1;0;1;0] [0;1;1;1;0] [0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10100 d1=11100 d1a=- *)
Lemma sbc7_14472_09 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0RF_0LE---_1LB0LF_1RA1LG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [0] [1;0;0] [0] [1;0;1;0;0] [1;1;1;0;0] [1;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_14472_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_1LE1RB_1RA0LC_0RE1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14472_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14472_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_0LC1RF_1LC1RE_1RB1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14472_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_1RE0RA_1LC0LE_1RG---_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14472_14 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LE_1RE0RA_1LC0LE_1RG---_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
