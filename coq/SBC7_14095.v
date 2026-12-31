(* SBC7_14095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_00 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LA0RF_0LA1RD_1LG0RE_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LA1RF_0LA1RD_0RA0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RA_1LA0RF_0LA1RD_1LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RG_1LA1RF_0LA1RD_0RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RG_1LA1RF_0LA1RD_0RA1LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0LG_0RF1RE_1LA1RC_1RG---_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0LG_0RF1RE_1LA1RE_1RG---_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14095_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14095_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RA_0RF1RE_1LF0LC_1RC1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14095_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RE_1LA1RD_1RG0LD_0RB---_1RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14095_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1LA1RD_---0LD_0RG0LG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14095_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RG_---0LA_1LA1RE_1RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14095_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RD_1LE1RA_0LA1LD_---1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14095_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1LB1RE_0RG0LC_1LD---_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14095_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1LB1RE_0RG1LB_---0LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
