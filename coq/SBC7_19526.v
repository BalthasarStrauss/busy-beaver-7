(* SBC7_19526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19526_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RF1LD_1LE1LG_0LF0LD_1LA0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LF1RD_1RE1RG_0RF0RD_1RA0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19526_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RF1LD_1LE1LG_0LF0LD_1LC0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LF1RD_1RE1RG_0RF0RD_1RC0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19526_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RF1LD_1RC1LE_0LB0LG_---0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LF1RD_1LC1RE_0RB0RG_---0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19526_03 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LF0LD_1LE---_0RA0LG_1RE0RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RF0RD_1RE---_0LA0RG_1LE0LA_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19526_04 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LF0RD_1RA1LE_0LC---_1LG0LF_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RF0LD_1LA1RE_0RC---_1RG0RF_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19526_05 : ~halts (TM_from_str "1RB1LC_1LC0RC_0RF0LD_0LE0RB_1LA1LG_1LD1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0LF0RD_0RE0LB_1RA1RG_1RD1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19526_06 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RF0LD_1LE1RA_0LC1LG_1RD1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19526_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_---0LD_0LE0RG_1LF0LE_0LG0RD_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_---0RD_0RE0LG_1RF0RE_0RG0LD_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19526_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF0RB_0RE1RG_1LC1RF_1RD0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19526_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD1RB_1RE0LE_1LA0RF_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19526_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LF0LD_0RE1LA_0RA1RC_1RC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RF0RD_0LE1RA_0LA1LC_1LC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19526_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LF0LD_0RE1LA_0RA1RC_1RC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RF0RD_0LE1RA_0LA1LC_1LC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19526_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LF1LA_---1RE_1RB0RD_0RC0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RF1RA_---1LE_1LB0LD_0LC0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19526_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LF1LA_---1RE_1RB0RD_1RB0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RF1RA_---1LE_1LB0LD_1LB0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19526_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LF1LA_---1RE_1RB0RD_1RE0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RF1RA_---1LE_1LB0LD_1LE0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
