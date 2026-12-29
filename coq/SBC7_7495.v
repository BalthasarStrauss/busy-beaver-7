(* SBC7_7495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_1LF0RE_1RG0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LF_1RF0LE_1LG0RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_1LF1LB_0RG0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LF_1RF1RB_0LG0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_1LF1LB_1RG0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LF_1RF1RB_1LG0RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RF_1LF1RB_1RG0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LF_1RF1LB_1LG0RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0LF_0RA---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0RF_0LA---_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0RF_0LA---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0LF_0RA---_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7495_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0RF_0LA0LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0LF_0RA0RB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7495_07 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0RF_0LA1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0LF_0RA1RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7495_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0RF_0LA1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0LF_0RA1RF_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0RF_0LG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0LF_0RG---_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA0RF_0RG---_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA0LF_0LG---_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA1LF_0RC---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA1RF_0LC---_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA1LF_0RF0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA1RF_0LF0LD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA1LF_0RF0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA1RF_0LF0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7495_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA1RG_0LA1LF_0RF1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA1LG_0RA1RF_0LF1RB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
