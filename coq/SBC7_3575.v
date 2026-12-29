(* SBC7_3575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LG_0LC1LF_1RC---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0RG_0RC1RF_1LC---_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RD_0LC1LF_0LG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LD_0RC1RF_0RG---_1LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RD_0LC1LF_0LG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LD_0RC1RF_0RG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RG_0LC0LF_1LG---_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LG_0RC0RF_1RG---_0LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RG_0LC0LF_1LG---_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LG_0RC0RF_1RG---_0LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC0LF_1LG---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC0RF_1RG---_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC0LF_1LG---_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC0RF_1RG---_1LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC0LF_1LG---_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC0RF_1RG---_1LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC1LF_0LG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC1RF_0RG---_1LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC1LF_0LG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC1RF_0RG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3575_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC1LF_1LG---_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC1RF_1RG---_1LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3575_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0RD_1LA0LD_1LD1RF_0LF0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0LD_1RA0RD_1RD1LF_0RF0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3575_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LC_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RC_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3575_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LF_1RF0LD_0RA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RF_1LF0RD_0LA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3575_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LF_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RF_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
