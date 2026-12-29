(* SBC7_3346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3346_00 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RB_0RC1RD_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3346_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RE_0RC0LB_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3346_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RE_0RC0LE_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3346_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RE_0RC1LD_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3346_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_0LA0RE_0RC1RD_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3346_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_1LA0LG_1LC0RA_0LE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_1RA0RG_1RC0LA_0RE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3346_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_1LA0LG_1LC1LC_1RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LF_1RA0RG_1RC1RC_1LB1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3346_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LA0LD_1LF1LC_1LD---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LG_0RA0RD_1RF1RC_1RD---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3346_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LA0RB_1RF0LB_0LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3346_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LA0RB_1RF0LB_1LG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3346_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LA0RB_1RF0LE_0LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3346_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LA0RB_1RF1LD_0LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3346_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LA0RB_1RF1RD_0LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_3346_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_0LE---_1LA1LF_1LB0LD_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LG_0RE---_1RA1RF_1RB0RD_0LE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3346_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RG_1LA0LD_1LF1LC_1LD---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1RD1LG_1RA0RD_1RF1RC_1RD---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
