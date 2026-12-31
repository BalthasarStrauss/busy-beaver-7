(* SBC7_14530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14530_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RD0LC_---0RG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=111 *)
Lemma sbc7_14530_01 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RG0LC_---0RD_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14530_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1LE_1RB0LC_0RD1RG_1RE---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14530_03 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_---1LE_0RA0LE_1LC0LG_1LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14530_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1RA1LE_1RD0LC_1LD0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14530_05 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD---_0RE0LE_1LA0LG_1LG0RD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14530_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD---_0RE0LE_1LA0LG_1LG0RD_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14530_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD---_1RE0LG_1RF0LB_1LE0RD_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14530_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD0LG_1RE0RA_1LF---_1LA0LC_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14530_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD0RG_1LE0LD_1RA1LF_0LD0RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14530_10 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LC_1RE0RG_1LF---_1LA0LC_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14530_11 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LC_1RE1RG_1LF---_1LA0LC_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14530_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1RG_1LE0LD_1RA1LF_0LD0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14530_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LB_1LF1RE_0RD---_0LG0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14530_14 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LB_1LF1RE_0RD---_0LG0RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
