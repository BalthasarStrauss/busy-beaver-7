(* SBC7_16903.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16903) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16903_00 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LA1RE_1RG0LE_0RF1LA_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16903_01 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB0RA_---1LE_1RF0LG_1LD1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB0LA_---1RE_1LF0RG_1RD1LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16903_02 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0LG_---0LE_0RF1LA_0LA0RB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16903_03 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_1LB1LB_0RA---_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_1RB1RB_0LA---_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16903_04 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_1LB1LB_0RA---_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_1RB1RB_0LA---_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16903_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_1LB1LB_0RA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_1RB1RB_0LA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16903_06 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LD0RF_1LG0LE_1RA1LB_0RA---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RD0LF_1RG0RE_1LA1RB_0LA---_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16903_07 : ~halts (TM_from_str "1RB1RD_1RC1LD_1RD---_1LE0RF_1RG1LA_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16903_08 : ~halts (TM_from_str "1RB1RD_1RC1LD_1RD---_1LE0RF_1RG1LA_0RG0LD_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16903_09 : ~halts (TM_from_str "1RB1RD_1RC1LD_1RD---_1LE0RF_1RG1LA_0RG0LF_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16903_10 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0LD_0RE0LF_1LF0RF_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_0RA0RD_0LE0RF_1RF0LF_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16903_11 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LD---_0RE1LE_1RA0LF_1LG0RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16903_12 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RE0LB_1RA0LF_1LG0RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_16903_13 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_1RG0LB_0LD1LF_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_16903_14 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_1RG0LB_0LD1LF_0RA1RG_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
