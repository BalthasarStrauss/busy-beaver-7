(* SBC7_18434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18434_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18434_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18434_02 : ~halts (TM_from_str "1RB0LC_1RC1RD_1RD1LF_1RE0RG_1LA0RC_0RF0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18434_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1RC_1LE1RB_0LF---_0RG0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18434_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RA0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18434_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RA_0LG0LE_0RC1LF_0RA---_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18434_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RA1LE_0LA1LF_0RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18434_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RA1LE_1LB1LF_0RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18434_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RA1LE_1LE1LF_0RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18434_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LE_1LE1RB_0LB1LB_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18434_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0RE0LD_0LC1LB_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18434_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0RE0LD_0LC1LB_0LF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18434_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0RE0LD_0LC1LB_0LG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18434_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_0RE0LD_0LC1LB_1LE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18434_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1RF0LE_1LD1RC_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
