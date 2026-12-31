(* SBC7_20022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_00 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1LE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1RE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_01 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1LE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1RE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_02 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1LE1LF_0RA0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1RE1RF_0LA0LA_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_03 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1LE1LF_1RB0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1RE1RF_1LB0LA_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_04 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1RE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1LE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_05 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1RE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1LE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20022_06 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD1LD_0RE1LF_0LB0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD1RD_0LE1RF_0RB0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20022_07 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD1LD_0RE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD1RD_0LE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20022_08 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA0LD_1LC1LG_---1RF_1RA0RC_1LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_09 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1LE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1RE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20022_10 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1LE1LF_0RA0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1RE1RF_0LA0LA_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_11 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1LE1LF_1RB0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1RE1RF_1LB0LA_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_12 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1RE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1LE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_13 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1RE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1LE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20022_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RB1LD_1LE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LB1RD_1RE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
