(* SBC7_13674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13674_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1LB_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1RB_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13674_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1LB_1RB1LF_0LB1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1RB_1LB1RF_0RB1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13674_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RB_1RB1LF_1LA0LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_1RA0RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13674_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RF_1RB1LC_0LC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LF_1LB1RC_0RC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13674_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13674_05 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_1LE1LB_0LA1LE_1RA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_1RE1RB_0RA1RE_1LA0RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13674_06 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_1LE1LF_1RC1RA_0LA1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_1RE1RF_1LC1LA_0RA1RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_13674_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1RG_1RB1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1LG_1LB1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13674_08 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1RF_1LF0LD_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13674_09 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RA_1LA1LF_0LA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LA_1RA1RF_0RA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13674_10 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RF_1RB1LF_1LA0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LF_1LB1RF_1RA0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13674_11 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RG_1RB1LF_1LA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LG_1LB1RF_1RA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13674_12 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RG_1RG1LF_1LA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LG_1LG1RF_1RA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13674_13 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE1RB_0RA1LF_0LA1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE1LB_0LA1RF_0RA1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13674_14 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RD_1RE0LB_0RF1LF_0LA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
