(* SBC7_19589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_00 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1RB1RE_1LA0RF_0LA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1LB1LE_1RA0LF_0RA1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19589_01 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_02 : ~halts (TM_from_str "1RB1LD_1LC0LG_0LD1RA_1RB0RE_---1RF_1LA0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RG_0RD1LA_1LB0LE_---1LF_1RA0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_03 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RE0RA_0LE0RC_1RF0LA_1RB0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19589_04 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1RA_1LG0LE_0RF0RG_1LE0LD_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_---1LA_1RG0RE_0LF0LG_1RE0RD_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19589_05 : ~halts (TM_from_str "1RB1LD_1LC0RA_1LD0LC_1LE0LA_0LF1RE_1RF1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1RD0RC_1RE0RA_0RF1LE_1LF1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19589_06 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RB1RA_1RB1LE_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LB1LA_1LB1RE_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19589_07 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RB1RA_1RB1LE_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LB1LA_1LB1RE_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_08 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LC_0LF0LE_0LC1LD_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RC_0RF0RE_0RC1RD_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_09 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_10 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19589_11 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RE0RD_0LD1LB_1RG1RF_0RC0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_12 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1RB_0RF1LE_0LA---_1RG0LC_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD1LB_0LF1RE_0RA---_1LG0RC_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_13 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1RB_0RF1LE_0LA---_1RG0LC_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD1LB_0LF1RE_0RA---_1LG0RC_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19589_14 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LD1RB_0RF1LE_0LA---_1RG0LC_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LB_0RD1LB_0LF1RE_0RA---_1LG0RC_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
