(* SBC7_19868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19868_00 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0RE_0RD1LE_0LA1RB_1LD1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0LE_0LD1RE_0RA1LB_1RD1RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19868_01 : ~halts (TM_from_str "1RB1LF_0RC1LG_1LD0RE_0RD1LE_0LA1RB_1LD1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1RD0LE_0LD1RE_0RA1LB_1RD1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19868_02 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD---_1LE1RB_0LA0LE_1RD0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RG_1LD---_1RE1LB_0RA0RE_1LD0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19868_03 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD0RE_0LC---_1LF1RG_1LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19868_04 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0LA_1RC0RB_0LA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19868_05 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0LC_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19868_06 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0RE0RE_1RC0RG_0LA0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19868_07 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RD_0LE0LF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19868_08 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RD_0LE0LF_1RB1LC_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19868_09 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_0LE---_1LB1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19868_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_0LE---_1LB1LF_1RF0LG_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19868_11 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RB_1LE0LA_---1LF_1LG0LD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LB_1RE0RA_---1RF_1RG0RD_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19868_12 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_0LB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_0RB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19868_13 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_0LB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_0RB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19868_14 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD---_1LE1LB_0LA0LE_1RB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD---_1RE1RB_0RA0RE_1LB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
