(* SBC7_2682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LB1LF_0LE0LA_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RB1RF_0RE0RA_0LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LB1LF_0LE0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RB1RF_0RE0RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LB1LF_0LE0LA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RB1RF_0RE0RA_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LG1LF_0LE0LA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RG1RF_0RE0RA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1LG1LF_0LE0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1RG1RF_0RE0RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_0LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RB1LF_0LE0LA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LB1RF_0RE0RA_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RG1LF_0LE0LA_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LG1RF_0RE0RA_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RG1LF_0LE0LA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LG1RF_0RE0RA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RG1LF_0LE0LA_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LG1RF_0RE0RA_0LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2682_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RG1LF_0LE0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LG1RF_0RE0RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
