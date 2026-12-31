(* SBC7_15157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15157_00 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE0RA_1RF0LB_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15157_01 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15157_02 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15157_03 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RG_1RE0LD_1LC1RF_0LD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15157_04 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RG_1RE0LD_1LC1RF_1LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15157_05 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD---_1LE---_1LA1RF_0RA1LF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15157_06 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD---_1LA0RF_0RF0RB_1LG0LF_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15157_07 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD0LC_0LE0RG_1LF0RC_1RA1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15157_08 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD0LE_0LE0RG_1LF0RC_1RA1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15157_09 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD0LE_1LB0RG_1LF0RC_1RA1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15157_10 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD0RB_1LE1RA_0LF1RB_0LA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15157_11 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD0RB_1LE1RA_0LF1RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15157_12 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD1LF_1LA0LE_1LC0RB_1RA0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15157_13 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD1LF_1LA0LE_1LC0RB_1RA0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_15157_14 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LB0LD_1LE---_0LF0LC_1RG0RF_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [1] [0;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.
