(* SBC7_12557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12557_00 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD0LE_1LE0RF_1LC0LE_1RA---_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12557_01 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD1LA_0RE---_1LF1RG_0LC0RD_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12557_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD---_1RE0LD_0RC0LF_1RA1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12557_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD---_1RE0LD_1LF0LF_1RA1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_04 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_05 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_06 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_07 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_09 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_10 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RG0LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12557_11 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RG0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12557_12 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1LB_---0LE_1RA0LF_0LB1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12557_13 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1LB_---0LE_1RF0LF_0LB1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12557_14 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1RG_---0LE_1RA0LF_0LB1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.
