(* SBC7_16158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_00 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD---_1LA0RF_0RF0LB_0RG0LF_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16158_01 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16158_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD---_1LA0RF_0RF1RD_0RG0LD_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16158_03 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RF_0LA0LF_1LD1LG_0LA1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0LF_0RA0RF_1RD1RG_0RA1RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16158_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RB_1LE1RA_0LF1RF_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16158_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RC_0RE0RE_1LF1LG_1LD0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LC_0LE0LE_1RF1RG_1RD0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16158_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RF_1RC---_0RF1RC_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RF_1RC---_0RF1RC_0RG0LC_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16158_08 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RF_1RC---_0RF1RC_0RG0LF_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_0LA0RB_0LF---_1LC1LG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_0RA0LB_0RF---_1RC1RG_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_0LA0RB_1RA0LF_1LC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_0RA0LB_1LA0RF_1RC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_0LA0RF_0LF0RB_1LC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_0RA0LF_0RF0LB_1RC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA0LG_0LF0RB_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA0RG_0RF0LB_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_13 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA0RD_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA0LD_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16158_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA1LB_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA1RB_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
