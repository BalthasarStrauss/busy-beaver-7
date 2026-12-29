(* SBC7_7100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC0RG_0RA1LF_0LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC0LG_0LA1RF_0RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC0RG_0RA1LF_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC0LG_0LA1RF_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC0RG_0RA1LF_0LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC0LG_0LA1RF_0RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_05 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_06 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_07 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_08 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_09 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB0LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_10 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA0LF_1RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA0RF_1LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7100_11 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA1LF_0LD0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA1RF_0RD0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7100_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA1LF_0LD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA1RF_0RD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7100_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA1LF_0LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA1RF_0RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7100_14 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1LG_0RA1LF_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1RG_0LA1RF_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
