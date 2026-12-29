(* SBC7_5283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_5283_00 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1RD_0LB0LF_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1LD_0RB0RF_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_5283_01 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1RD_0LB0LF_1LE0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1LD_0RB0RF_1RE0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_02 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_0LF0LF_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_0RF0RF_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_03 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_04 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_05 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_06 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_07 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_1LF0LG_0RE---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_1RF0RG_0LE---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_1LF0LG_0RE---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_1RF0RG_0LE---_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_09 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_1LF0LG_1RE---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_1RF0RG_1LE---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_10 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LD_1LF0LG_1RE---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RD_1RF0RG_1LE---_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_11 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LG_0LF0LF_0LB0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RG_0RF0RF_0RB0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_12 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LG_0LF0LF_0LB0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RG_0RF0RF_0RB0LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5283_13 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LG_0LF0LF_1RE0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RG_0RF0RF_1LE0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5283_14 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0RD_0LE1LD_0LB0LF_1LE1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0LD_0RE1RD_0RB0RF_1RE1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
