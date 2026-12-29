(* SBC7_6063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6063_00 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_1LG1LE_1LF1RB_1LC1LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_1RG1RE_1RF1LB_1RC1RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6063_01 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_1RC1LE_1LF1RB_1LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_1LC1RE_1RF1LB_1RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6063_02 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_1RC1LE_1LF1RB_1LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_1LC1RE_1RF1LB_1RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6063_03 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LG_0RE1LE_1LG0LF_0RA---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RG_0LE1RE_1RG0RF_0LA---_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6063_04 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LG_1LF1LE_1LG0LF_0RA---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RG_1RF1RE_1RG0RF_0LA---_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6063_05 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LG_1RC1LE_1LG0LF_0RA---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RG_1LC1RE_1RG0RF_0LA---_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6063_06 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LG_1RG1LE_1LG0LF_0RA---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RG_1LG1RE_1RG0RF_0LA---_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_6063_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1LG_1LE1LA_0LF0LD_0RA0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1RG_1RE1RA_0RF0RD_0LA0RC_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6063_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD---_1LE0RB_1RG0LF_1LD1RD_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6063_09 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LF_1RE---_0LC1RB_0LG1LF_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6063_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LE_0LC---_0LG1RF_0LC0LG_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6063_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LE_0LC0LF_0LG0RD_1LG---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6063_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1LE_0LC0LF_0LG0RD_1RE---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_6063_13 : ~halts (TM_from_str "1RB0RE_1RC0RB_0RD0RA_1RE1LD_0LD0LF_---1LG_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6063_14 : ~halts (TM_from_str "1RB0RE_1RC0RB_0RD1LA_1RE0LF_0LD0RA_1LD1LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
