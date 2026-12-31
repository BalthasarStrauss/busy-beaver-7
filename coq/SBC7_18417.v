(* SBC7_18417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18417_00 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RA_1RC1LE_0RA1RF_0RG0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18417_01 : ~halts (TM_from_str "1RB0LC_1RC0LF_0RD---_1LE1RG_0LB0RC_0RD1LE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18417_02 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0LD_0RE0RG_1RF0RE_1RA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18417_03 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RA_0RE0LD_0LC1LB_0RG1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18417_04 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RF_1RE1LA_1RG0RB_0RE1LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18417_05 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RF_1RE1LA_1RG0RB_0RE1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18417_06 : ~halts (TM_from_str "1RB0LC_1RC0LG_0RD1LE_1LE1RA_0LF0RG_1LA0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18417_07 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RA_0LE0LD_1RF1RC_0RB---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18417_08 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RA_0LE0LD_1RF1RC_0RG---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18417_09 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1LE_1LE1RA_0LF0RB_0LG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_18417_10 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1LE_1LE1RA_0LF0RB_0LG0LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18417_11 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1LE_1LE1RA_0LF0RB_0LG0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18417_12 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1LE_1LE1RA_0LF0RB_1LG0LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18417_13 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1LE_1LE1RA_0LF1LG_0LA0LA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18417_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_0RD1LE_1LE1RA_0LF1LG_0LA0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
