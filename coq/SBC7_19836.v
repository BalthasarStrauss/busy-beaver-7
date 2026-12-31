(* SBC7_19836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_00 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_0LA1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_01 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_0LD1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_02 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_0RB1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_03 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_0RC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_04 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_0RF1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_05 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LB1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_06 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_07 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RA1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RE1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_10 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1RF1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19836_11 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_1RF1RG_1LC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19836_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD---_0LG0RE_0RF0LD_1LD1LA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD---_0RG0LE_0LF0RD_1RD1RA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19836_13 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD---_0LG0RE_0RF0LD_1LD1LA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD---_0RG0LE_0LF0RD_1RD1RA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19836_14 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD---_0LG0RE_0RF0LD_1LD1LA_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD---_0RG0LE_0LF0RD_1RD1RA_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.
