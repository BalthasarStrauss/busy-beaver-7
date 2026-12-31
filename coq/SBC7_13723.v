(* SBC7_13723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13723_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE0RA_1LC0LG_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE0LA_1RC0RG_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13723_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE0RF_1LA0LG_1RB0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE0LF_1RA0RG_1LB0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13723_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE0RF_1LA0LG_1RB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE0LF_1RA0RG_1LB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13723_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE0LG_0LB1RF_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE0RG_0RB1LF_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13723_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB1LD_1LE1LG_0LB1RF_1RB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB1RD_1RE1RG_0RB1LF_1LB1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13723_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RC0LD_1LE0RA_1LA0LG_1LC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LC0RD_1RE0LA_1RA0RG_1RC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13723_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RD1LD_1LE0LG_0LC1LF_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LD1RD_1RE0RG_0RC1RF_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13723_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RD1LD_1LE1LG_0LC1LF_1RB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LD1RD_1RE1RG_0RC1RF_1LB1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13723_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0LB1RB_1RA1RE_0RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13723_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0LB1RB_1RA1RE_0RA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13723_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0LB1RB_1RA1RE_0RA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13723_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0LB1RB_1RB1RC_0RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13723_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0LB1RB_1RB1RC_0RA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13723_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0LB1RB_1RB1RC_0RA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13723_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
