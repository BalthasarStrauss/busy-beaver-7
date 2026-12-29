(* SBC7_6674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC0LF_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_01 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_02 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_04 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_05 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_06 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1LE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_07 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1LE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6674_08 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB0RG_0RA0LB_0LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB0LG_0LA0RB_0RC0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_09 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LF_0RA0LF_0LC0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RF_0LA0RF_0RC0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LF_0RA0LF_0LC0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RF_0LA0RF_0RC0LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_11 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LG_0RA1LB_0LC0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RG_0LA1RB_0RC0LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6674_12 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE0LD_1LB1LG_0RA1LB_0LC1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE0RD_1RB1RG_0LA1RB_0RC1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6674_13 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RF0LD_1LE0RC_0LC0LE_0RA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LF0RD_1RE0LC_0RC0RE_0LA1LF_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6674_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RF0LD_1LE0RG_0LC0LE_0RA1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1LF0RD_1RE0LG_0RC0RE_0LA1LF_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
