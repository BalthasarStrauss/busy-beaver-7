(* SBC7_8142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8142_00 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RD_1LE1RB_1LF0LG_0LA1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LD_1RE1LB_1RF0RG_0RA1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8142_01 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE0LG_0LF0LG_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE0RG_0RF0RG_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8142_02 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE0LG_0LF0RF_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE0RG_0RF0LF_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8142_03 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE0LG_0LF1RB_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE0RG_0RF1LB_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8142_04 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1LA_0LF0LG_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1RA_0RF0RG_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8142_05 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1LA_0LF1RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1RA_0RF1LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8142_06 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1LG_0LF1RB_0LA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1RG_0RF1LB_0RA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8142_07 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1LG_0LF1RB_0LA0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1RG_0RF1LB_0RA0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8142_08 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1LG_0LF1RB_0LA0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1RG_0RF1LB_0RA0RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8142_09 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1LG_0LF1RB_0LA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1RG_0RF1LB_0RA0RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8142_10 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1RB_0LF0LG_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1LB_0RF0RG_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8142_11 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1RB_0LF0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1LB_0RF0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8142_12 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1RB_0LF0RG_0LA0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1LB_0RF0LG_0RA0RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8142_13 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1RB_0LF0RG_0LA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1LB_0RF0LG_0RA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8142_14 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RE_1LE1RB_0LF1LC_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LE_1RE1LB_0RF1RC_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.
