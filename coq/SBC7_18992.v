(* SBC7_18992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18992_00 : ~halts (TM_from_str "1RB0RE_0LC0RF_1RG0RD_0LE1RA_1LF1RG_0LC1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18992_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RD1RA_1RC0RF_1LD1RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18992_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1RD_1LA0LD_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18992_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RB1RD_1LA0LD_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18992_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD0RB_1LA0LD_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18992_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1RD_1LA0LD_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_06 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_0LA1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_07 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_0LA1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_08 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_0LA1RF_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_09 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_1LB1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_10 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_1LB1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_11 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_1LB1RF_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18992_12 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_1RG1RF_1RB0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18992_13 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1RC_1RE0LC_1RG1RF_1RF0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18992_14 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RD1RC_1RE---_1RF0LB_0LB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
