(* SBC7_19240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19240_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_0LE0LF_1LC0RB_1RG0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19240_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LF0LD_0LE0LF_1LC0RE_1RG0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE1LB_1LA0LF_0LC1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE1RB_1RA0RF_0RC1RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE1LC_0RF0LF_0LC1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE1RC_0LF0RF_0RC1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RB0LD_1LE0LD_1RB0LD_1RA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RB0LD_1LE0LD_1RB0LD_1RA1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_0RE1LA_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_0RE1LA_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RB---_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RB---_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RD1RB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RD1RB_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19240_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RE0RF_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LB1LE_1RE0RF_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19240_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_0LE1LA_1LC---_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
