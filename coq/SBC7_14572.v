(* SBC7_14572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14572_00 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RG1LD_1LE---_1RF0LG_0LC0RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RB_0LG1RD_1RE---_1LF0RG_0RC0LA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14572_01 : ~halts (TM_from_str "1RB0RB_1LC1LB_1RE1LD_1LE---_1RF0LG_0LC0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RB_1LE1RD_1RE---_1LF0RG_0RC0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14572_02 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_14572_03 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LD1LA_0LG0LE_0RF1LC_1LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RD_1RD1RA_0RG0RE_0LF1RC_1RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14572_04 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LF1LD_0RE0LB_1LG0RF_1RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RD_1RF1RD_0LE0RB_1RG0LF_1LA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14572_05 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD0RA_1LE---_1RF0LF_0LG1RB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD0LA_1RE---_1LF0RF_0RG1LB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14572_06 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LF0LD_0RE---_0RC0LG_1RG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0RF0RD_0LE---_0LC0RG_1LG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14572_07 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LG1RD_1LA0LC_0LF1RE_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0RG1LD_1RA0RC_0RF1LE_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14572_08 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RE0LD_1RA1LG_---1RF_1LE0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14572_09 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB0LC_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB0RC_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14572_10 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB0LC_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB0RC_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14572_11 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14572_12 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB1RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB1LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14572_13 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14572_14 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA0LC_0LA1RA_1RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA0RC_0RA1LA_1LG1LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
