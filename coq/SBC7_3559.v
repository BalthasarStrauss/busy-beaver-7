(* SBC7_3559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1RF---_0LF1LG_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1LF---_0RF1RG_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RE_0LF0RG_1LB0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LE_0RF0LG_1RB0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_0LF---_1LB0LC_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_0RF---_1RB0RC_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_0LF0RA_0RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_0RF0LA_0LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_0LF0RD_0RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_0RF0LD_0LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_0LF0RD_0RB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_0RF0LD_0LB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_0LF0RG_0RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_0RF0LG_0LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_0LF1LF_0RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_0RF1RF_0LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF---_1LB1RC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF---_1RB1LC_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF---_1LB1RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF---_1RB1LC_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF---_1LB1RC_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF---_1RB1LC_1LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF0RA_1LA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF0LA_1RA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF0RD_1LA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF0LD_1RA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF0RD_1LA1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF0LD_1RA1LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3559_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RG_1LF0RG_1LA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LG_1RF0LG_1RA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
