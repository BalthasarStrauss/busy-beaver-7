(* SBC7_14263.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14263) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LG_0LC0RG_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RG_0RC0LG_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14263_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_1LF1LA_0LC0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_1RF1RA_0RC0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_1LF1LA_0LC0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_1RF1RA_0RC0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14263_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA0LB_0LF1LD_0LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA0RB_0RF1RD_0RC0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14263_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG1LD_0LE0RD_1RF0LA_0RA1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LA---_0LF1LA_0LG0RA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RA---_0RF1RA_0RG0LA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LA---_0LF1LA_0LG0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RA---_0RF1RA_0RG0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LA---_0LF1LA_0LG0RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RA---_0RF1RA_0RG0LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14263_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1LA0LB_1LD0RA_0RG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RC_1RA0RB_1RD0LA_0LG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14263_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1RE1LE_0RA0LB_1LG---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RC_1LE1RE_0LA0RB_1RG---_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA---_0LF1LA_0LC0RA_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA---_0RF1RA_0RC0LA_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14263_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA---_0LF1LA_0LC0RA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA---_0RF1RA_0RC0LA_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA---_0LF1LA_0LC0RA_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA---_0RF1RA_0RC0LA_0LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA---_0LF1LA_0LC0RA_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA---_0RF1RA_0RC0LA_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14263_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA---_0LF1LA_0LC0RA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA---_0RF1RA_0RC0LA_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
