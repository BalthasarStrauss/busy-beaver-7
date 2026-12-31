(* SBC7_14982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14982_00 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RB_0RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14982_01 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RC_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14982_02 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RD0LB_0RF1RF_0RA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14982_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF1RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14982_04 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RF1RF_0RA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14982_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1RC_1RE0LB_0RG0RF_0RA---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14982_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD0LC_1LD0LE_1RF1RB_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14982_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD0LC_1LE1RG_1LC1RF_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14982_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD1LC_1RA1LB_---0RD_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14982_09 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD1LC_1RA1LB_0LG0RD_0RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14982_10 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD1LC_1RA1LB_0LG0RD_0RE0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14982_11 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RF1RD_1LB1RC_0RD0LE_0RD1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14982_12 : ~halts (TM_from_str "1RB0RF_0LC1RF_---1RD_1LE1RB_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14982_13 : ~halts (TM_from_str "1RB0RF_0LC1RF_---1RD_1LE1RD_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14982_14 : ~halts (TM_from_str "1RB0RF_0LC1RF_0RA0LD_1LE0RC_1RA0LB_0RG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D B [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.
