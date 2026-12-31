(* SBC7_18704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18704_00 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1RD_0RG0RE_1LC1RA_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18704_01 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1RD_0RG0RE_1LC1RA_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18704_02 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RD0LB_0LA0RE_1RF0LC_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18704_03 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0LB_0LA0RE_1RF0LC_0RD0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18704_04 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RE0LD_1LB0LF_0RC0RA_0RE---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_1LE0RD_1RB0RF_0LC0LA_0LE---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18704_05 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RF0LD_0LE---_0LB1LF_1RG0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18704_06 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RF0LD_0LE---_1LB1LF_1RG0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE---_0LB0LG_1RC0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE---_0RB0RG_1LC0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE0LG_0LB0LD_0RG---_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE0RG_0RB0RD_0LG---_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18704_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1LF_0LB0LD_0RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1RF_0RB0RD_0LG0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1LF_0LB0LD_1RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1RF_0RB0RD_1LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1LG_0LB0LD_0RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1RG_0RB0RD_0LG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1LG_0LB0LD_1RC---_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1RG_0RB0RD_1LC---_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1LG_0LB0LD_1RC0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1RG_0RB0RD_1LC0RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18704_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA1LD_1LE1LG_0LB0LD_1RC1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA1RD_1RE1RG_0RB0RD_1LC1RE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
