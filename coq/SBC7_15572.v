(* SBC7_15572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15572_00 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_1RE0LG_1LF0RG_---0LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_1LE0RG_1RF0LG_---0RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15572_01 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_1RE0LG_1LF0RG_---0RB_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_1LE0RG_1RF0LG_---0LB_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15572_02 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RB_1RE0LG_1LF1LB_---0LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LB_1LE0RG_1RF1RB_---0RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15572_03 : ~halts (TM_from_str "1RB1LC_0RC1LG_0LD1RG_0RE0LF_1LF0RB_0LA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0RD1LG_0LE0RF_1RF0LB_0RA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15572_04 : ~halts (TM_from_str "1RB1LC_0RC1LG_0RD1RG_0LE1LD_0LF0LB_1LB---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_0LD1LG_0RE1RD_0RF0RB_1RB---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15572_05 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0LD_0RE0LB_0RF1LF_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0RD_0LE0RB_0LF1RF_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15572_06 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0LE_0LA0LG_1RF0LB_0RD---_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0RE_0RA0RG_1LF0RB_0LD---_0LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15572_07 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0LE_0LA0RF_0RF---_1RB0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0RE_0RA0LF_0LF---_1LB0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15572_08 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0LF_0RD1LE_0LA1RB_0RG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0RF_0LD1RE_0RA1LB_0LG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15572_09 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RD_0LA1LE_1RF---_1RB0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LD_0RA1RE_1LF---_1LB0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15572_10 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RE_0LA0LB_0LF1RB_0RD---_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LE_0RA0RB_0RF1LB_0LD---_1RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15572_11 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RE_0LA0LB_0LF1RB_1RE0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LE_0RA0RB_0RF1LB_1LE0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15572_12 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RE_0LA0LB_0LF1RB_1RG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LE_0RA0RB_0RF1LB_1LG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15572_13 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RE_0LA0LB_0RF1RB_0LD0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LE_0RA0RB_0LF1LB_0RD0RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15572_14 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RE_0LA0LB_0RF1RB_1LA1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LE_0RA0RB_0LF1LB_1RA1RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.
