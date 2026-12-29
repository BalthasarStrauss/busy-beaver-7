(* SBC7_1759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_00 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RG_1RE1RG_1RF1RB_0RB1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD0LG_1LA0RE_1RD1LF_0LB---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD0RG_1RA0LE_1LD1RF_0RB---_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD0LG_1LA0RE_1RD1LF_1RE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD0RG_1RA0LE_1LD1RF_1LE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_03 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD0LG_1LE0LB_1RF0LC_1RD0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD0RG_1RE0RB_1LF0RC_1LD0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1759_04 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB---_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1759_05 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB---_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_06 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB---_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB---_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_07 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB---_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB---_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_08 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB---_1LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB1RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_11 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_0LB1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_0RB1RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_1RE0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_1LE0RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LA0RE_1RD1LF_1RE0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RA0LE_1LD1RF_1LE0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1759_14 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LG_1LE0LB_1RF0LC_1RD0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD1RG_1RE0RB_1LF0RC_1LD0LF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
