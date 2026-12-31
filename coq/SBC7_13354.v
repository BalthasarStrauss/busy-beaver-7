(* SBC7_13354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13354_00 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LD0RE_0LA0RE_1RF---_1LG0RG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_01 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD0LE_1LE1RB_1RF0RG_---1LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_02 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD1LE_0LE1RB_1RF0RG_1LA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_03 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD0LF_0LE0RE_---1LF_0LA0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13354_04 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD1LF_0RE0RC_1LB0LG_---0LA_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_05 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD---_0LA0RB_1LF0RF_0RG0LD_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_06 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD---_0LA0RB_1LF0RF_1RG0LD_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_07 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD---_0LA0RB_1LF0RG_0LG0LD_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_08 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD---_0LA0RB_1LF0RG_1LE0LD_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_09 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD---_1RF0RB_1LF0RF_0LG0LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_10 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LE_0RG0LA_0LA0RF_1RD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_11 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1LE_0RG0LA_0LA0RF_---1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13354_12 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1RC_0RF0RB_1LF0RF_0RC0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13354_13 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD---_0LE1LD_1RA1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13354_14 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0RG_---1LE_1LA0RF_0RD0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
