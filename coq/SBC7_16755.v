(* SBC7_16755.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16755) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16755_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1RG0LE_1LF1LB_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_1LG0RE_1RF1RB_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16755_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1RG0LE_1LF1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_1LG0RE_1RF1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16755_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1RG0LE_1LF1RC_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_1LG0RE_1RF1LC_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16755_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD0LC_1LB0RE_0RF0LC_1RG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16755_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD0LC_1LB0RE_0RF1LB_1RG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16755_05 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD0LC_1LB0RE_0RF1LG_1RG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16755_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD0LC_1LB0RE_0RF1RB_1RG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16755_07 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD1RC_1LD1LE_1LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LD1LC_1RD1RE_1RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16755_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1LD_0LB0LE_1LF1RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1RD_0RB0RE_1RF1LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16755_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LF0RD_1RE0LC_0RC1RG_0LD1LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16755_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG0LD_0RA1LE_1LF---_0LC0LC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_16755_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG0RD_1LE1RC_0LF0LF_1RF1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C A [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16755_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG1RD_1RE---_1LF0LC_0LG1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LG1LD_1LE---_1RF0RC_0RG1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16755_13 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16755_14 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
