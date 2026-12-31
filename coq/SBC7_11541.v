(* SBC7_11541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11541_00 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11541_01 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LD1RD_0LE0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11541_02 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LD1RD_0LE0RC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11541_03 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LD1RD_1RC0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_04 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1LE1LB_1LF0RA_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1RE1RB_1RF0LA_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_05 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1LE1LB_1LF0RA_1LG1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1RE1RB_1RF0LA_1RG1LC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_06 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RA0LE_1LC0LF_1LG0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LA0RE_1RC0RF_1RG0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_07 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RA0LE_1LC0LF_1LG0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LA0RE_1RC0RF_1RG0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_08 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RD1LB_1LF0RA_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LD1RB_1RF0LA_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_09 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RD1LB_1LF0RA_1LG1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LD1RB_1RF0LA_1RG1LC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_10 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RE1LF_1LC0RA_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LE1RF_1RC0LA_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11541_11 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RE1LF_1LC0RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LE1RF_1RC0LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11541_12 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_0RB1LB_0RA0RF_1LB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11541_13 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_0RB1LB_0RA0RF_1LB0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11541_14 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_0RB1LB_0RA0RF_1LB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.
