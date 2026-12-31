(* SBC7_14828.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14828) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14828_00 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0LG_0RF1LC_0LA1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0RG_0LF1RC_0RA1RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14828_01 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0LG_0RF1LC_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0RG_0LF1RC_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14828_02 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0LG_1RF1LC_0LC1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0RG_1LF1RC_0RC1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14828_03 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RF_0LA0RG_0LC---_0RD0RE_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14828_04 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RF_0LA0RG_0LC---_0RD1RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14828_05 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RF_0LA1RB_0LC---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14828_06 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RF_0LA1RB_0LC0RB_1RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14828_07 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE---_0RB1RF_0RC0LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14828_08 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE---_0RB1RF_0RC0LF_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14828_09 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE---_0RB1RF_0RC0LF_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14828_10 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14828_11 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14828_12 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14828_13 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14828_14 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
