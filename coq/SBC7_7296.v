(* SBC7_7296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7296_00 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD0LD_1LA0RE_0RF0LA_0RG0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_7296_01 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD1RF_0LE0LA_0LB1LC_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RD_1LD1LF_0RE0RA_0RB1RC_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_7296_02 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD1RF_0LE0LA_0LB1LC_0RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RD_1LD1LF_0RE0RA_0RB1RC_0LG0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_7296_03 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD1RF_0LE0LA_1LC0RD_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RD_1LD1LF_0RE0RA_1RC0LD_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_7296_04 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD1RF_0LE0LA_1LC1LC_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RD_1LD1LF_0RE0RA_1RC1RC_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_7296_05 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD1RF_0LE0LA_1RD1LC_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RD_1LD1LF_0RE0RA_1LD1RC_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7296_06 : ~halts (TM_from_str "1RB1LB_0RC1LE_0LD1RB_0RE0LF_1LF0RA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7296_07 : ~halts (TM_from_str "1RB1LB_0RC1LE_0LD1RG_1LE---_0LF0RB_1RB1LA_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7296_08 : ~halts (TM_from_str "1RB1LB_0RC1LE_0LD1RG_1LE---_0LF0RB_1RB1LA_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_7296_09 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD0RA_1LE0LD_0LF1RD_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_1RD0LA_1RE0RD_0RF1LD_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7296_10 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RF_1RE0LB_0LD0LA_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_1RD1LF_1LE0RB_0RD0RA_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7296_11 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RF_1RE0LB_0LD0LA_0RG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_1RD1LF_1LE0RB_0RD0RA_0LG0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7296_12 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RG_1LE---_0LF0RB_1RB1LA_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7296_13 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RG_1LE---_0LF0RB_1RB1LA_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7296_14 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD1RC_1LE0LA_1LA0LD_0LG1RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD1LC_1RE0RA_1RA0RD_0RG1LE_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.
