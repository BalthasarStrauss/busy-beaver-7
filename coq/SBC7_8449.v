(* SBC7_8449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8449_00 : ~halts (TM_from_str "1RB1LE_0LC0LG_---1RD_0RE---_1LF1RB_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_---1LD_0LE---_1RF1LB_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_01 : ~halts (TM_from_str "1RB1LE_0LC0LG_---1RD_0RE0LB_1LF0RF_0LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_---1LD_0LE0RB_1RF0LF_0RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8449_02 : ~halts (TM_from_str "1RB1LE_0LC0LG_---1RD_0RE1LB_1LF1RD_0LA1RC_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_---1LD_0LE1RB_1RF1LD_0RA1LC_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8449_03 : ~halts (TM_from_str "1RB1LE_0LC0LG_---1RD_0RE1LG_1LF1RD_0LA0RB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_---1LD_0LE1RG_1RF1LD_0RA0LB_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8449_04 : ~halts (TM_from_str "1RB1LE_0LC0LG_---1RD_0RE1LG_1LF1RD_0LA0RB_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_---1LD_0LE1RG_1RF1LD_0RA0LB_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8449_05 : ~halts (TM_from_str "1RB1LE_0LC0LG_---1RD_1LC0RE_1LF1RB_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_---1LD_1RC0LE_1RF1LB_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_06 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE---_1LF0RC_0LA0LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE---_1RF0LC_0RA0RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_07 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE0LB_1LC0RF_0LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE0RB_1RC0LF_0RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_08 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE0LB_1LC0RF_0LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE0RB_1RC0LF_0RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_09 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE0LB_1LC0RF_0LA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE0RB_1RC0LF_0RA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_10 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE0LB_1LF0RC_0LA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE0RB_1RF0LC_0RA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_11 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE0LB_1LF0RF_0LA1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE0RB_1RF0LF_0RA1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8449_12 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE0LF_1LC0RC_0LB1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE0RF_1RC0LC_0RB1LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_8449_13 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE1LB_1LF0RC_0LA1LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE1RB_1RF0LC_0RA1RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_8449_14 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LA1RD_0RE1LB_1LF0RC_0RF1LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RG_0RA1LD_0LE1RB_1RF0LC_0LF1RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
