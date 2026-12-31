(* SBC7_15033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15033_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LA0LD_1LA0RC_1RA---_1RB0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RA0RD_1RA0LC_1LA---_1LB0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15033_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LA0LD_1LA1RB_1RA---_1RB0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RA0RD_1RA1LB_1LA---_1LB0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15033_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1LA0LB_1RA0LB_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15033_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1LA0LD_1RA0LB_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15033_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1LA0LD_1RA0RG_0RB0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15033_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LB_1RE1RG_1LF0RA_0RE1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15033_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LB_1RA0LB_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15033_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LB_1RA0LB_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15033_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LB_1RA0LD_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15033_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA0LB_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15033_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA0LB_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15033_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA0LB_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15033_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA0RG_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15033_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RA_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15033_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
