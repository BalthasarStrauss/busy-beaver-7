(* SBC7_19274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RF0LE_1LD1RE_---1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RF0LE_1LD1RE_---1RG_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RF0LE_1LD1RE_0LB1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RF0LE_1LD1RE_0RA1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RF0LE_1LD1RE_1RB1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC0LD_1RF0LE_1LD1RF_1LD1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19274_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1RE0LD_0LF0RB_1LC0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19274_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LG_0LF1LE_1LC0LD_0RA---_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RG_0RF1RE_1RC0RD_0LA---_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19274_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LG_1LF1LE_1LC0LD_0RG---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RG_1RF1RE_1RC0RD_0LG---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19274_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RC_1RB1LE_1LF0LD_1LD1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LC_1LB1RE_1RF0RD_1RD1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19274_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_1LC0RB_1LF1LF_1LC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19274_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LE_1LD0LC_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19274_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0RA_0LE---_1RG0LF_1LE1RF_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19274_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0RA_0LE---_1RG0LF_1LE1RF_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
