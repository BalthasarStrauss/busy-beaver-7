(* SBC7_15203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15203_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RA0LD_1LA0RG_0LF1LD_0LC0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LA0RD_1RA0LG_0RF1RD_0RC0LF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15203_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LC_0LB1LA_0LF0RE_1RA0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15203_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LC_0LB1LA_0LF1RA_1RA0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15203_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LC_0LB1LA_1LF1RA_---0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15203_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LC_0RB1LF_1RD0LD_0LE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15203_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RE1LD_1RE1RB_0RG0LF_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15203_06 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RF1LD_0LE0RA_1RF0LF_0RB1LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15203_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15203_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LF_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15203_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RG0LD_1LA---_0LF1LF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LG0RD_1RA---_0RF1RF_0RC0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15203_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RB0LF_0RD1RA_0LA0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15203_11 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RB0RF_1LB0LD_1RA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1LB0LF_1RB0RD_1LA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15203_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_15203_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1LB_1RC1LF_0RA0LD_1RA---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1RB_1LC1RF_0LA0RD_1LA---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_15203_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1LB_1RE1LF_0RA0LD_1RA---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1RB_1LE1RF_0LA0RD_1LA---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.
