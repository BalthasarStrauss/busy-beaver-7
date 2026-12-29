(* SBC7_467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_467_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1LE1RB_1RC0LC_1LG0RA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110000 d1=110100 d1a=1101 *)
Lemma sbc7_467_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1LE1RB_1RC0LC_1LG1RA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_467_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_0LE0LD_0LF0LF_1RA1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_0RE0RD_0RF0RF_1LA1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_467_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_0LE0LD_0LF0RD_1RA1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_0RE0RD_0RF0LD_1LA1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_467_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_0LE0LD_1RB0LF_1RA1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_0RE0RD_1LB0RF_1LA1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_467_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_0LE0LD_1RB0LF_1RE1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_0RE0RD_1LB0RF_1LE1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_467_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_1LE0LG_0RF0LC_0LD0LA_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_1RE0RG_0LF0RC_0RD0RA_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_467_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF0LC_0RB1LC_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF0RC_0LB1RC_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_467_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1LC_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1RC_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_467_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1LC_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1RC_1LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_467_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1LC_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1RC_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_467_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1RD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1LD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_467_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1RD_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1LD_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_467_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1RD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1LD_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_467_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1RD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1LD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
