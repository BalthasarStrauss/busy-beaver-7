(* SBC7_7473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7473_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LA1RB_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RA1LB_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7473_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LA1RB_0LD0LG_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RA1LB_0RD0RG_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7473_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LA1RB_0LG0LD_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RA1LB_0RG0RD_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LA1RB_1RG0LD_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RA1LB_1LG0RD_1RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LG0LF_0RA0LG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RG0RF_0LA0RG_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LG0LF_0RA0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RG0RF_0LA0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_0LG0LF_0RG0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_0RG0RF_0LG0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RF_1LF1RB_0RF0LG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LF_1RF1LB_0LF0RG_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA0LF_0RA0LD_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA0RF_0LA0RD_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA0LF_0RG0LD_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA0RF_0LG0RD_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA0RF_0LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA0LF_0RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA0RF_0LG0LD_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA0LF_0RG0RD_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA0RF_0RG0LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA0LF_0LG0RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA1LF_0RC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA1RF_0LC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7473_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RG_0LA1LF_0RG0LD_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LG_0RA1RF_0LG0RD_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
