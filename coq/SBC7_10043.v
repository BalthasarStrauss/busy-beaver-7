(* SBC7_10043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10043_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA0LD_0RA0RA_0LE0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA0RD_0LA0LA_0RE0RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA0LD_0RA0RF_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA0RD_0LA0LF_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA0LD_0RA0RF_0LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA0RD_0LA0LF_0RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA0LG_0RA0RF_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA0RG_0LA0LF_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LA_0RA0RG_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RA_0LA0LG_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LA_0RA0RG_0LC0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RA_0LA0LG_0RC0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LG_0RA0RF_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RG_0LA0LF_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10043_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB0LD_1LA---_1LB0RA_0LE0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LB0RD_1RA---_1RB0LA_0RE0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB0LD_1LA1LA_0RA0RG_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LB0RD_1RA1RA_0LA0LG_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB0LD_1LA1LA_0RA0RG_0LC0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LB0RD_1RA1RA_0LA0LG_0RC0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_10043_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB1LD_0RB1LC_1RF0RB_1RG0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_10043_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RB1LD_0RB1LC_1RF0RB_1RG0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RC0LD_0RB1LA_0RA0RG_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LC0RD_0LB1RA_0LA0LG_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RC0LD_0RB1LA_0RA0RG_0LC0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LC0RD_0LB1RA_0LA0LG_0RC0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10043_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RC0LD_1LA1LA_0RA0RG_0LC0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LC0RD_1RA1RA_0LA0LG_0RC0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
