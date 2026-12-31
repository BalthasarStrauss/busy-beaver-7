(* SBC7_16270.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16270) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_00 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RA1LD_1RB0LE_0LF---_0RA1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0LA1RD_1LB0RE_0RF---_0LA1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RA1LD_1RB0LE_0LF---_0RA1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_0LA1RD_1LB0RE_0RF---_0LA1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_02 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_0LG0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_0RG0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_0LG0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_0RG0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_04 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_05 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_06 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16270_07 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_08 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_09 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_10 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_11 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RA1LD_0RB0LF_---0LC_1LG0LE_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LB_1LA1RD_0LB0RF_---0RC_1RG0RE_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16270_12 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1LD_1LA0LC_0RF---_0RC0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1RD_1RA0RC_0LF---_0LC0LG_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_13 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_---0RE_0LF0RG_0RB0LC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_---0LE_0RF0LG_0LB0RC_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16270_14 : ~halts (TM_from_str "1RB1LE_1LC0RC_0LA1RD_---0RE_0LF1RF_0RB0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_0RA1LD_---0LE_0RF1LF_0LB0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
