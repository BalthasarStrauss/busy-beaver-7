(* SBC7_19251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19251_00 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0LE1RA_1LC1RF_0RD1LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19251_01 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0RE1LB_0LF1RA_1LC0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_19251_02 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0RE1LG_0LB1RF_1RA---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19251_03 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0RE1LG_0LB1RF_1RB---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19251_04 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0RE1LG_0LF1RA_1LC---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19251_05 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0RE1LG_0LF1RA_1LC0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19251_06 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RD0LC_0RE1RA_0LF1RA_1LC0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19251_07 : ~halts (TM_from_str "1RB0RG_1LC1LA_1RF0LD_1LE1LF_0LC0LE_0RA---_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1LF0RD_1RE1RF_0RC0RE_0LA---_0LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19251_08 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LD0RB_1LE0LB_1LF0RA_0RE---_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RB_1RD0LB_1RE0RB_1RF0LA_0LE---_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19251_09 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LD1LC_1LE0LB_1LF0RA_0RE---_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RB_1RD1RC_1RE0RB_1RF0LA_0LE---_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19251_10 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE1LD_0LC0RB_0RF0RA_---0RB_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19251_11 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE1LD_0LC0RB_0RF0RA_---1LG_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19251_12 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE1LD_0LC1LE_0RF0RA_---0RB_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_19251_13 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RF1LD_1LE1LF_0LC1LE_0RA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RC_1LF1RD_1RE1RF_0RC1RE_0LA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19251_14 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RF0LD_1LE1LF_0LC0LE_0RA---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_1LF0RD_1RE1RF_0RC0RE_0LA---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
