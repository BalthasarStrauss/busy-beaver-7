(* SBC7_2987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2987_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF0RE_0LC1RE_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF0LE_0RC1LE_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2987_01 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LA_0LC1RC_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RA_0RC1LC_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2987_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LA_0LC1RE_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RA_0RC1LE_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_0LA0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_0RA0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_0LG0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_0RG0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_0RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_0LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_0RD0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_0LD0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_1LB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_1RB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_1LE0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_1RE0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_1LG0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_1RG0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2987_10 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1LE_1RC---_1RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1RE_1LC---_1LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2987_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1RA_0LC1LB_0LG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1LA_0RC1RB_0RG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2987_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RC_1LF0RB_0RA1RA_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LC_1RF0LB_0LA1LA_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2987_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RD_1RB0LE_1LA1RF_1LD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2987_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_1LA0LD_0RC1RC_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
