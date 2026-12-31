(* SBC7_15807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15807_00 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB1LB_1LF0RE_1LA0RF_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB1RB_1RF0LE_1RA0LF_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15807_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB1LE_0LF1LE_0LA0RE_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB1RE_0RF1RE_0RA0LE_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15807_02 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB1LG_0LF1LE_0LA---_1RC0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB1RG_0RF1RE_0RA---_1LC0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15807_03 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB1LG_0LF1LE_0LA---_1RC0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB1RG_0RF1RE_0RA---_1LC0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15807_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB1RG_1LF0RE_1LA0RF_0LA0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB1LG_1RF0LE_1RA0LF_0RA0RF_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_05 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_0RD0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_06 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_0RD1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_0RD1LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_1RB0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_1RB1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_1RB1LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_1RG1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RA0LF_1RG1LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_13 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RF0LF_1RB0LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_15807_14 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_0LA0LE_0RF0LF_1RB1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.
