(* SBC7_3997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3997_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_---1RE_1LE1RF_1LC0LG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_---1LE_1RE1LF_1RC0RG_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3997_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_0RG0RA_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_0LG0LA_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1LC0RA_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1RC0LA_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1LC0RA_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1RC0LA_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3997_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RG0RA_0LC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LG0LA_0RC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3997_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1LC0RA_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1RC0LA_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1LC0RA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1RC0LA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1RF0RA_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1LF0LA_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RG1RE_1RF0RA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LG1LE_1LF0LA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3997_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1LG1RE_1LC0RA_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1RG1LE_1RC0LA_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
