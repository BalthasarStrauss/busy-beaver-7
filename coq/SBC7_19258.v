(* SBC7_19258.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19258) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19258_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LE0LA_0RF0RC_0RB0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19258_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1RD1RA_0LF0RA_---1RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_19258_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1RE1LE_0LF1RA_---1LG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1LE1RE_0RF1LA_---1RG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RE_0RF0RA_0LB0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19258_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RE_1RF0RA_0LC0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RE_1RF0RA_1LF0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RF_0RF0RA_0LB0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RF_0RF0RA_0LB0LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RA1RF_0RF0RA_0LB0LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_0LB0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_0LB0LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_0LB0LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1LC0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1LC0LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19258_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_1RD1RE_0RF0RA_1LE0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
