(* SBC7_18935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18935_00 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RF_---0LE_1RF1LB_1LG1RG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18935_01 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LD0RF_1LE0LE_1RF1LB_1LD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18935_02 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0RA_1LC0LE_1LF0RC_0LG0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18935_03 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LB0RF_1LE0LE_1RF1LB_1LD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18935_04 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LD0LG_1RE0RB_1RF1LC_1LA---_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18935_05 : ~halts (TM_from_str "1RB0RC_1RC1RE_0LD0RF_1RF1LB_1LD0LD_1LE1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18935_06 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD---_1RE0LA_1LF0RG_0LB0LF_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_18935_07 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0RC_0LE0RA_0LF0LG_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18935_08 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0RG_1LE1RB_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18935_09 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RE_0LA0LC_0RB0RG_0LD---_1RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18935_10 : ~halts (TM_from_str "1RB0RC_1RC1RF_1RD1LG_1LE0RB_1LF0LE_1RA0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18935_11 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_0LB1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18935_12 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_0RF1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18935_13 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_1LD0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18935_14 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LC1LD_1LA0LE_0LF---_1LD1RC_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
