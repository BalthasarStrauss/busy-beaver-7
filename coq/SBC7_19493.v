(* SBC7_19493.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19493) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19493_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RG_1RE0LB_1RB0RF_0RB---_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19493_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RG_1RE0LB_1RB0RF_0RB---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19493_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RG_1RE0LB_1RB0RF_0RC---_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19493_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RD1RG_1RF0LE_1LA---_1RB0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19493_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LE_1RB1LD_1LG0LF_1RE1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RE_1LB1RD_1RG0RF_1LE1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19493_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LE_1RB1LD_1LG1LF_0LB0RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RE_1LB1RD_1RG1RF_0RB0LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19493_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LD_0LA1RE_0RG0RF_1RA0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F D [1] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19493_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LE_1RB1LA_0LB0LF_1LE0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA1RE_1LB1RA_0RB0RF_1RE0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19493_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LE_1RB1LD_0LB0LF_1LE0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA1RE_1LB1RD_0RB0RF_1RE0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19493_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0LG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0RG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19493_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0LG0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0RG0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19493_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0LG0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0RG0RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19493_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0LG0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0RG0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19493_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0RG0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0LG0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19493_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_0RG0LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_0LG0RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
