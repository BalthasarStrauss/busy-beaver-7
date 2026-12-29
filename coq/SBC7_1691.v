(* SBC7_1691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_1691_00 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LB0RB_1LF0RE_0LD1RF_0LG---_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1691_01 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD---_1RB1RE_1RG0LF_1LA1LF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD---_1LB1LE_1LG0RF_1RA1RF_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_1691_02 : ~halts (TM_from_str "1RB0LB_1RC0RD_1RD0RB_1LE1RG_0LF1RE_0LB0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1691_03 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RB0RF_0LG1RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LB0LF_0RG1LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1691_04 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RB0RF_0LG1RF_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LB0LF_0RG1LF_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1691_05 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RB1RF_0LB1RG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LB1LF_0RB1LG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1691_06 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RB1RF_1LF1RG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LB1LF_1RF1LG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1691_07 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RB1RF_1RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LB1LF_1LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_1691_08 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RG0RF_0LG0LC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LG0LF_0RG0RC_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_1691_09 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD---_1LA1LD_1RG0RF_1RB0LC_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD---_1RA1RD_1LG0LF_1LB0RC_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_1691_10 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD0LE_0LA1LC_1RF1LD_0RB1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD0RE_0RA1RC_1LF1RD_0LB1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_1691_11 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD0LE_0LA1LC_1RF1LG_0RB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD0RE_0RA1RC_1LF1RG_0LB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1691_12 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD0RA_1RE1LC_0RF1LG_1LC1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1691_13 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD0RG_1LA1LD_1RB0RF_0RC0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD0LG_1RA1RD_1LB0LF_0LC0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1691_14 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
