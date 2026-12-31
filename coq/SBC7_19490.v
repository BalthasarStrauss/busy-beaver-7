(* SBC7_19490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_00 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LA_1LE0RF_0RD---_0LG1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RA_1RE0LF_0LD---_0RG1LG_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_01 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LA_1LE0RG_0RF---_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RA_1RE0LG_0LF---_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19490_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RD_0LE0LG_1RF1LC_0RC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19490_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RE_0LB1LE_0RF0RD_0RG1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0LE_0RB1RE_0LF0LD_0LG1LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19490_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_1RD---_0RG1LE_1RF1LB_1LB0RD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1LD---_0LG1RE_1LF1RB_1RB0LD_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19490_05 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD1RG_0LB---_0LB1LF_0RC0RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD1LG_0RB---_0RB1RF_0LC0LE_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19490_06 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD1RG_0LB---_0LB1LF_0RC0RE_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD1LG_0RB---_0RB1RF_0LC0LE_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19490_07 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD1RG_0LB---_0LB1LF_0RC0RE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD1LG_0RB---_0RB1RF_0LC0LE_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_08 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LG_0LE0RE_1RF---_0RE1RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RG_0RE0LE_1LF---_0LE1LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_09 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_10 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RG_0RF---_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LG_0LF---_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_11 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE1LE_0RF---_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE1RE_0LF---_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19490_12 : ~halts (TM_from_str "1RB1LC_1LA0LG_0RD1RB_0LF1RE_0RF0LE_1LB0RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_13 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LA_1LE0RE_1LF1RD_0LG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RA_1RE0LE_1RF1LD_0RG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19490_14 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LA_1LE0RF_0RD---_0LG1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RA_1RE0LF_0LD---_0RG1LG_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
