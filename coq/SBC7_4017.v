(* SBC7_4017.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4017) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RE_1RB0LC_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LE_1LB0RC_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RF_1RB0RG_1LD0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LF_1LB0LG_1RD0RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RF_1RB1RG_1LD0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LF_1LB1LG_1RD0RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4017_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RF_1RB1RG_1LD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LF_1LB1LG_1RD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RG_1RB0LC_1LD0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LG_1LB0RC_1RD0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4017_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RG_1RB0LC_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LG_1LB0RC_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4017_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RG_1RB0LC_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LG_1LB0RC_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RG_1RB0LC_1LD1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LG_1LB0RC_1RD1RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4017_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB0LD_1LA1RG_1RB0LC_1LD1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB0RD_1RA1LG_1LB0RC_1RD1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
