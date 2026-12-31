(* SBC7_16558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16558_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LC_1LE0RG_1LA---_0LD1RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LD_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0LD_0RE1LF_1LA0RE_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LD0RD_0LE1RF_1RA0LE_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16558_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0RC_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0RD_0RB0LE_1LA0LG_1RE---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0RD_0RB0LE_1LA0RD_1RE---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0RD_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD0RD_0RB0LE_1LA1LG_1RE---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16558_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD1LB_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD1LC_0RB0LE_1LA0RD_1RE---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16558_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD1LC_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16558_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD1RC_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16558_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RD1RD_0RB0LE_1LA0RD_1RE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16558_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0LD_0LC0LF_1LA1RE_0RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0RD_0RC0RF_1RA1LE_0LE---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16558_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RE0RD_1LA0RB_0LF0LD_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0LE0LD_1RA0LB_0RF0RD_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
