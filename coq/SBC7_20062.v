(* SBC7_20062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_20062_00 : ~halts (TM_from_str "1RB1RB_1RC0RB_1RD1RG_1LE0LD_0LF1LD_1RE1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_20062_01 : ~halts (TM_from_str "1RB1RB_1RC0RB_1RD1RG_1LE0LD_1LF1LD_1RA1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20062_02 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20062_03 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20062_04 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20062_05 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20062_06 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RF_1LF0LE_---1LD_0RG0LA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20062_07 : ~halts (TM_from_str "1RB1RB_1RC0RD_0RD---_0RE1RB_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LD_0LD---_0LE1LB_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20062_08 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC0LE_0RG0LF_1LE0LF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20062_09 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC1LE_---1RF_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20062_10 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC1LE_---1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20062_11 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC1RE_---1LF_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20062_12 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_1LA0LD_0LF0LG_1LE---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD0LA_1RA0RD_0RF0RG_1RE---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20062_13 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LC0LD_0LE1LD_1RE1RB_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20062_14 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LC0LD_0LE1LD_1RF1RB_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
