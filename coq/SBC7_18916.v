(* SBC7_18916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RA_1LA0LE_1RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RA_1LA0LE_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_02 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RA_1LA0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RA_1LA0LG_1RA1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RE_1LA0LE_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RE_1LA0LE_1RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RE_1LA0LE_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RE_1LA0LE_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RE_1LA0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RG_1LA0LE_1RA1RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RG_1LA0LE_1RA1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE1RG_1LA0LE_1RA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_1RE0LD_0LC0RF_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18916_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RF0LD_1LE---_1LA0LA_0LA1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_18916_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LB_1LA0LB_1RG0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.
