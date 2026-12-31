(* SBC7_13326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13326_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA0RA_1RE1RD_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13326_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA0RA_1RE1RD_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13326_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA0RA_1RE1RD_1RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13326_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA0RA_1RE1RD_1RA0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13326_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1LE0RA_1RE1RD_1RA0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13326_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1RC0RA_1RE1RD_1RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_13326_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1RC0RA_1RE1RD_1RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13326_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RA0RD_1LA0LE_0LD1LB_0RG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LA0LD_1RA0RE_0RD1RB_0LG---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13326_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RA0RD_1LA0LE_0LD1LF_0RG---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LA0LD_1RA0RE_0RD1RF_0LG---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13326_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RB0LD_1LE0LG_1LF1RF_0RA0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LB0RD_1RE0RG_1RF1LF_0LA0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13326_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_0LB0RA_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13326_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_0LB0RA_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13326_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_1LD0RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13326_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1RD_1RA1LE_0RA0LD_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13326_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1RD_1RA1LE_0RA0LF_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
