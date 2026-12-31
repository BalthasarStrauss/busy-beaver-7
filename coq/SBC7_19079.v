(* SBC7_19079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19079_00 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1LC_1RE0LA_1LC0RA_1RE1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1RD1RC_1LE0RA_1RC0LA_1LE1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1LC_1RE0LC_1LC0RA_1LB---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19079_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_---0LE_1LF0LB_1RA1LA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19079_03 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_---0LE_1LF0LB_1RA1LA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LF1RD_1RE0LE_0RC0RB_0LD1LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_05 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RE1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_06 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1LB_0RE1LA_1LF1RC_0LC0RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19079_07 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RF1LD_0RE1RD_1LB0LE_1RA---_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19079_08 : ~halts (TM_from_str "1RB0RF_0LC1LA_0RF1LD_0LE0LG_1RF0LB_1LB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RA_0LF1RD_0RE0RG_1LF0RB_1RB1LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_09 : ~halts (TM_from_str "1RB0RF_0LC1LA_0RF1LD_0LE0LG_1RF0LB_1LB1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RA_0LF1RD_0RE0RG_1LF0RB_1RB1LC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_10 : ~halts (TM_from_str "1RB0RF_0LC1LA_0RF1LD_0LE1LG_1RF0LB_1LB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RA_0LF1RD_0RE1RG_1LF0RB_1RB1LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19079_11 : ~halts (TM_from_str "1RB0RF_0LC1LA_1RF1LD_1LE0RE_0LC0LG_0RD0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RA_1LF1RD_1RE0LE_0RC0RG_0LD0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_19079_12 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LC_0LE0LE_0LF0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RC_0RE0RE_0RF0RA_1LG0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_19079_13 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LC_0LE0RB_0LF0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RC_0RE0LB_0RF0RA_1LG0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_19079_14 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LC_1RB0LE_0LF0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RC_1LB0RE_0RF0RA_1LG0LE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
