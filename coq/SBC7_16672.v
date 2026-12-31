(* SBC7_16672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_00 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_0LF0LD_0RD0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_01 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_0LF0LD_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_02 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_0LF0LD_0RD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_03 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_1LC0LD_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_04 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_1LC0LE_0RG---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_05 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LE0RA_1LC0LE_0RG---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16672_06 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD---_1RE0LE_0RF0LC_1RG0RF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16672_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD---_1LE0RB_0LF0LG_0RB1LD_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD---_1RE0LB_0RF0RG_0LB1RD_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16672_08 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD---_1LE0RB_0LF0LG_1RB1LD_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD---_1RE0LB_0RF0RG_1LB1RD_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16672_09 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LB_1LE1RF_0LF---_1RG0LC_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16672_10 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LB_1LE1RF_0LF---_1RG0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16672_11 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LC_1LE1RF_0LF1RC_0RB1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16672_12 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LG_1LE1RA_0LF---_0RB0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16672_13 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LG_1LE1RA_0LF---_1RB0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16672_14 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LG_1LE1RA_0LF---_1RC0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
