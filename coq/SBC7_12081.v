(* SBC7_12081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RC1RD_0RF1LB_0LD1LG_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LC1LD_0LF1RB_0RD1RG_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE0LD_1LA1LC_1RB1RA_0RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12081_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB0LB_0RA0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12081_03 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB0LD_0RA0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12081_04 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB0LF_0RA0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_05 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB0LG_1LC0RA_1LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE1RD_0RB0RG_1RC0LA_1RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_06 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB0LG_1LC0RA_1LB0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE1RD_0RB0RG_1RC0LA_1RB0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_07 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB0LG_1LC0RA_1LB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE1RD_0RB0RG_1RC0LA_1RB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_08 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB1LG_1LC0RA_1LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE1RD_0RB1RG_1RC0LA_1RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12081_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE1LD_0LB1LG_1LC0RA_1LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE1RD_0RB1RG_1RC0LA_1RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12081_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE0LE_0LB0RA_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE0RE_0RB0LA_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12081_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE0LG_0LB0RA_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE0RG_0RB0LA_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12081_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE0RA_0LB0RA_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE0LA_0RB0LA_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12081_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE0RA_0LB1RC_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE0LA_0RB1LC_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12081_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_0LE1RB_0LB0RA_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_0RE1LB_0RB0LA_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
