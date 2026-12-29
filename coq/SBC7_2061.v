(* SBC7_2061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RC_1LF0RD_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LC_1RF0LD_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RC_1LF1LG_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LC_1RF1RG_0RA0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RD_1LF0RC_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LD_1RF0LC_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RD_1LF0RD_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LD_1RF0LD_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RD_1LF1LG_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LD_1RF1RG_0RA0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RG_1LF0RC_0LA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LG_1RF0LC_0RA0RF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RG_1LF0RD_0LA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LG_1RF0LD_0RA0RF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_1RA1RG_1LF0RG_0LA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RE_1LA1LG_1RF0LG_0RA0RF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_0RE1RC_0LC---_1LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_0LE1LC_0RC---_1RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_0RE1RC_0LC---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_0LE1LC_0RC---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_0RE1RD_0LC---_1LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_0LE1LD_0RC---_1RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE1RC_1RB---_1LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE1LC_1LB---_1RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE1RC_1RB---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE1LC_1LB---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE1RD_1RB---_1LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE1LD_1LB---_1RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2061_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LF_1RE1RD_1RB---_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RF_1LE1LD_1LB---_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
