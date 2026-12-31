(* SBC7_14590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_00 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD0RG_1RD1RE_0RF0RA_1LC0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_01 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD1LC_1RA1RE_1RF0RA_0LC0RG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_02 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_03 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD1LC_1RD1RE_1RF0RA_0LC0RG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_04 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD1LC_1RD1RE_1RF0RA_1RG0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_05 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD---_0LE1LA_0RF0RA_1LG0LF_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_06 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD---_1LE1LA_0RF0RA_1LG0LF_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_07 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD---_1LE1LA_1RF0RA_0LA0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_08 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD---_1LE1LA_1RF0RA_1LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_09 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD0LF_1LE1LA_0RC0RA_1LG---_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14590_10 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD0RF_1LE1LD_1RA0LD_0RG1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_11 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RA1RG_0RG0RA_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_12 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_13 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_0LE1LA_0LB1LE_0RG0RA_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14590_14 : ~halts (TM_from_str "1RB0RB_1RC1RF_0RD---_0LE1LA_0LB1LE_0RG0RA_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
