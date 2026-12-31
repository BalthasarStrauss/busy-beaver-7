(* SBC7_18577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18577_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0RF0LG_1RF1LA_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18577_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_1RF0LG_0LF0RC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18577_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_1RF0LG_1LF0LA_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18577_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_1RF0LG_1LF0RE_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18577_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LA_1RF0LG_1LD---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18577_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LE_0RF0LG_1RC---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_18577_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LE_1RE0RF_0LC0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;0;0;1] [1;0;1;0;0;1] [1;0;1;0;1;0] [1;0;1] [0;0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18577_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LE_1RE0RF_0LC0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18577_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LB_0RD1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18577_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LB_1RA1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18577_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LB_1RB1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18577_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LB_1RB1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18577_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LB_1RE1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18577_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LG_1RE---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18577_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LG_1RE---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
