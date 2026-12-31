(* SBC7_14708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14708_00 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LF_1LE1RG_0LB1RC_1LE0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_01 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0LG_1LD1RE_0RA0LF_0LB1LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14708_02 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0RA_1LC1RE_0LF---_1LB1LG_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14708_03 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD0RA_1LC1RE_0LF---_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_04 : ~halts (TM_from_str "1RB0RC_1RC1RD_0RD1LG_1LE0LF_0LB1RD_0RA1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_05 : ~halts (TM_from_str "1RB0RC_1RC1RD_1LB0RE_1RE0LD_1LF1RG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_06 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LC_1RE1RF_0LF---_0RA1LG_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_07 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_08 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_09 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_10 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_11 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_12 : ~halts (TM_from_str "1RB0RC_1RC1RE_1RD1LG_1LE0LG_0LF0LB_1RD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14708_13 : ~halts (TM_from_str "1RB0RC_1RC1RF_0LD0RE_1RE0LD_1LF1RG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14708_14 : ~halts (TM_from_str "1RB0RC_1RC1RF_0LD1RE_1LB1LC_0RB1LA_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [0] [1;0] [0] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
