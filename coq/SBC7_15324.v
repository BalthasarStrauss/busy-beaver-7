(* SBC7_15324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15324_00 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RG_0LE---_0LA1RF_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15324_01 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA---_0RC0LA_1RE0RG_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15324_02 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0RE0LA_1LA0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15324_03 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0RE0LD_1LA0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15324_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_1RE0LD_1LE0LA_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15324_05 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD---_1LE0RE_0LB1RC_0LG0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD---_1RE0LE_0RB1LC_0RG0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15324_06 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15324_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_1LE---_1RF0RG_1RG0LA_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15324_08 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RG_1RE0LD_1LF0RC_---0LA_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15324_09 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD1RF_0RC0LE_---0RD_1RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15324_10 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD1LE_1RE0RC_0RF0LA_1LB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15324_11 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD1LE_1RE0RC_0RF0LA_1LB1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15324_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0RG_1LE0RB_0LF1RA_0RA0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15324_13 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0LF_0RF0RE_0RC1RD_1LB1LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15324_14 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RD_0RE0LE_1LF0LA_0RG0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
