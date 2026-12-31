(* SBC7_14426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1LD1LA_---0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA0LF_1RD1RA_---0RC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1LD1LA_---0LC_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA0LF_1RD1RA_---0RC_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1LD1LA_---0LC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA0LF_1RD1RA_---0RC_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1LD1LA_---1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA0LF_1RD1RA_---1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1LD1LA_---1RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA0LF_1RD1RA_---1LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14426_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1RD---_1RD1RC_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14426_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0RF_1RD---_1RD1RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1LE_0LF1LG_---0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1RE_0RF1RG_---0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1LE_0LF1LG_---0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1RE_0RF1RG_---0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14426_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1LF_0LD0RE_---1RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1RF_0RD0LE_---1LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1LF_0LF0LD_---0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1RF_0RF0RD_---0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14426_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1LF_0LF1LD_---0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1RF_0RF1RD_---0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1LF_1LF1LD_---1RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1RF_1RF1RD_---1LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1RF_1LD1LA_---0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1LF_1RD1RA_---0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14426_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA1RF_1LD1LF_---0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA1LF_1RD1RF_---0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
