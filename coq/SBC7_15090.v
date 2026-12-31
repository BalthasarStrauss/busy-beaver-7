(* SBC7_15090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_00 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_---0RE_1RA---_0LA0RC_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_---0LE_1LA---_0RA0LC_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_01 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_---0RE_1RA0RC_0LA1RG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_---0LE_1LA0LC_0RA1LG_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_02 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_---0RE_1RA0RF_0LA0RC_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_---0LE_1LA0LF_0RA0LC_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_03 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0LA0RE_1RA---_0LA0RC_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0RA0LE_1LA---_0RA0LC_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_04 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0LA0RE_1RA---_0LA0RC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0RA0LE_1LA---_0RA0LC_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_05 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0LA0RE_1RA---_0LA0RC_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0RA0LE_1LA---_0RA0LC_1RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_06 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0LB0RE_1RA---_0LA0RC_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0RB0LE_1LA---_0RA0LC_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_07 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0LF0RE_1RA---_0LA0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0RF0LE_1LA---_0RA0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_08 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0RB0RE_1RA---_0LA0RD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0LB0LE_1LA---_0RA0LD_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_09 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0RB0RE_1RA---_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0LB0LE_1LA---_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_10 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0RB0RE_1RA---_0LA0RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0LB0LE_1LA---_0RA0LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_11 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_0RC0RE_1RA---_0LA0RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_0LC0LE_1LA---_0RA0LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_12 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1LA0RE_1RA---_0LA1RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1RA0LE_1LA---_0RA1LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_13 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1LA0RE_1RA---_0LA1RD_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1RA0LE_1LA---_0RA1LD_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15090_14 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD0LF_1RA0RE_1RA---_0LA0RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD0RF_1LA0LE_1LA---_0RA0LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
