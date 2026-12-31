(* SBC7_20099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20099_00 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RG1LD_1LE0RE_0LC0LF_0RC---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RE_1LG1RD_1RE0LE_0RC0RF_0LC---_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20099_01 : ~halts (TM_from_str "1RB1RC_1LA0LF_1RE0RD_0RC---_0RB0LG_0LA1LE_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_20099_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_---0LD_1LE1RE_1RF0LG_0RG0RB_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_20099_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_0RE0RB_1LD0LF_1LG0RG_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_20099_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_0RE0RB_1LD0LF_1LG1RB_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_20099_05 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_0RE0RB_1LD0LF_1LG1RG_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_20099_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_0RE1RF_1LE0LF_0LB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_---1LD_0LE1LF_1RE0RF_0RB0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_20099_07 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB0LD_1LE0RD_0LF1LG_1LC1LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB0RD_1RE0LD_0RF1RG_1RC1RF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20099_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LB1LD_1RB0LE_1LF0RA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RB1RD_1LB0RE_1RF0LA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20099_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LF1LD_0RG0LE_1LC---_0LD0RA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RF1RD_0LG0RE_1RC---_0RD0LA_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20099_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LD0RC_1LE0LF_0LD1RD_0LB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RD0LC_1RE0RF_0RD1LD_0RB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [0] [0] [1;0] [1;1] [0;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20099_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LD0RC_1LE0LG_0LD0LF_0LB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RD0LC_1RE0RG_0RD0RF_0RB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20099_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LD0RC_1LE0LG_0LD1LF_1LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RD0LC_1RE0RG_0RD1RF_1RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20099_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LD1RC_0LB1LE_0RF0LD_0LB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RD1LC_0RB1RE_0LF0RD_0RB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20099_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1RD_1LB0LG_1LA0LF_1LD---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1LD_1RB0RG_1RA0RF_1RD---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
