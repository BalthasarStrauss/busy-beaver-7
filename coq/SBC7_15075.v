(* SBC7_15075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RA_1LE1RG_0LB---_0RD0LE_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RC_1LE1RG_0LB---_0RD0LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_02 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RF_1LE1RG_0LB---_0RD0LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_03 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RG_1LE1RG_0LB---_0RD0LE_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_04 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RF_0RB0LE_1LB0RD_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LF_0LB0RE_1RB0LD_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_05 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RF_0RB0LE_1LB0RE_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LF_0LB0RE_1RB0LE_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15075_06 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RD_0LE0RG_0RG1RF_1LB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_07 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1LG_1LE0LG_1RE0LB_1RD0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15075_08 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0LE0LF_0LA0RF_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15075_09 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0LE1LF_0LA0RF_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15075_10 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0LE1RC_0LA0RF_1LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15075_11 : ~halts (TM_from_str "1RB0RF_1RC0LG_0LD1LD_0LB0RE_1RF1LC_1LB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_0RD1RD_0RB0LE_1LF1RC_1RB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15075_12 : ~halts (TM_from_str "1RB0RF_1RC0LG_0LD1LE_0LB0RE_1RF0LD_1LB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_0RD1RE_0RB0LE_1LF0RD_1RB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15075_13 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0LD_1RE0RA_1LF0LD_---1LA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B A [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15075_14 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0LA_0LB1LE_1RA0LD_0LA0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0RA_0RB1RE_1LA0RD_0RA0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
