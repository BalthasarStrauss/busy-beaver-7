(* SBC7_18849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18849_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LC_1LE0RG_---1RF_1LA0LC_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18849_01 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LC_1RE1RG_0LF---_1LA0LC_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18849_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LF_1LE0LA_---0RC_0LG0RE_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18849_03 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LG_0LE---_1RF1LE_1LA0LC_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18849_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD0LC_1LC0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18849_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD0LD_0LE0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18849_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD0LE_0LE0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18849_07 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD0LE_1LB---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18849_08 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD1RD_1LC0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18849_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD1RE_1LC0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18849_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD1RF_1LC0LE_1LF0LE_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18849_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RD_1RA1LE_1RE0LF_1LD0LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18849_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RD_1RA1LE_1RF0LF_1LD0LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18849_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1LE0LD_1RA1LF_1RD0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18849_14 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1LE0LD_1RA1LF_1RF0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
