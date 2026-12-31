(* SBC7_19328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_---0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_---0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_---1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_---1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_---1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_---1LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_0LB1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_0RB1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_0RA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_0LA0LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LB0LD_1RB0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RB0RD_1LB0LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_0LF0LD_1LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_0RF0RD_1RC0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE1LG_1LF0LD_1LC0RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE1RG_1RF0RD_1RC0LB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19328_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---1LB_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---1RB_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19328_10 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF0LD_1LE1LG_0RA0LC_0LB1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0LF0RD_1RE1RG_0LA0RC_0RB1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19328_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0LC0LD_1RE1LF_0RF---_0LA0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0RC0RD_1LE1RF_0LF---_0RA0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19328_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LG_0RA1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RG_0LA1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19328_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LG_1RG1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RG_1LG1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19328_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_1LF0LG_0RG0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_1RF0RG_0LG0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
