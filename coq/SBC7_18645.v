(* SBC7_18645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18645_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD---_0RF1RE_1LA0LD_1RG0RC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18645_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD---_0RF1RE_1LA0LD_1RG0RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18645_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0RA_1RF1LC_1LC1RD_0RE1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18645_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RG_1RE0RC_1LA1RC_1LB---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18645_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LC0LD_0RB0LE_1LA1RG_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18645_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RF1RE_1LA0LD_1RG0RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18645_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RG0LE_1LD1RF_0LD---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18645_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18645_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18645_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18645_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_0LF0LA_1LD0LC_0RB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18645_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_0LF0LA_1LD0LC_0RB---_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18645_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_0LF0LA_1LD0LE_0RB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18645_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RG_0LF0LA_1LD0LE_0RB---_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18645_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LE_1RB0LA_1LD1RG_1RC---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
