(* SBC7_14870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14870_00 : ~halts (TM_from_str "1RB0RE_0RC1LA_0LD1LD_0RE0LF_1LF1RB_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_0RD1RD_0LE0RF_1RF1LB_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_01 : ~halts (TM_from_str "1RB0RE_0RC1LA_0LD1RB_0RE0LF_1LF0RF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_0RD1LB_0LE0RF_1RF0LF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_02 : ~halts (TM_from_str "1RB0RE_0RC1LA_0LD1RB_0RE0LF_1LF1LB_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_0RD1LB_0LE0RF_1RF1RB_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14870_03 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD---_1LD1LE_1RA0LF_1RA0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD---_1RD1RE_1LA0RF_1LA0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_04 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD0LG_0LA1RE_0LF0LG_1LC---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD0RG_0RA1LE_0RF0RG_1RC---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_05 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1LA_0LA1RE_0LF0LG_1LC---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD1RA_0RA1LE_0RF0RG_1RC---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_06 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1LA_0LA1RG_0LF1RB_1LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD1RA_0RA1LG_0RF1LB_1RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_07 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA---_0LF0RG_0LG---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_08 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA---_0LF0RG_1RE0LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_09 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA0RF_0LC0RF_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_10 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA0RF_0LF0RG_1LD0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_11 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA0RF_0LF0RG_1RC0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_12 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA0RG_0LC0RF_0LG---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_13 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA0RG_0LC0RF_0RC---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14870_14 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD1RA_0LA0RG_0LC0RF_0RC---_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
