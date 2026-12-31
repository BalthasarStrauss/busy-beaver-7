(* SBC7_13590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13590_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13590_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13590_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13590_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13590_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13590_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RG_0LE1LD_1RE1RF_0RA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13590_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RA_0LE1LD_1RB1RF_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13590_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RE_0LA1LD_1LE1RB_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13590_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RE_0LA1LD_1RF1RB_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13590_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD0LC_1LE1RG_0LB0RC_0LA---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13590_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LE_1LE1RG_0LB0RC_0LA---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13590_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LG_1LE0LG_0LB0RC_0LA---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13590_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1LG_1LE1RB_0LB0RC_0LA---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13590_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1RF_1LE1RG_0LB0RC_0LA---_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13590_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_0RD1RF_1LE1RG_0LB0RC_0LA---_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
