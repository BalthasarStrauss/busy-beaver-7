(* SBC7_18915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_00 : ~halts (TM_from_str "1RB0RC_1LC0RD_0RB0LD_1RA1LE_0RF---_1RB0LG_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18915_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LE---_1RD1LF_1RA1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_02 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RB1LD_1RB0LG_1RA1RF_0LD---_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_03 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RB1RD_---1LE_1RA0LF_1LG0LF_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_04 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RG0LD_1RE0LE_0RF0LA_0LA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB0LD_1LE0LD_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB0LD_1LE0LD_1RB0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB0LD_1LE1RG_1RB0LD_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB0LD_1LE1RG_1RB0LD_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0LE_1LA0LG_1RA0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0LE_1LA1LG_1RA0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0LG_1LA0LG_1RA0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0RC_1LA0LG_1RA0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0RG_1LA0LE_1RA1RD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18915_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RA_1LA0LE_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
