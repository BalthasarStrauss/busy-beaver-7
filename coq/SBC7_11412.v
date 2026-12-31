(* SBC7_11412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11412_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD1RG_1LE0RB_1LA0LF_1RB1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_01 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB---_1LD1LF_1LB0LG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB---_1RD1RF_1RB0RG_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_02 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB---_1LD1LF_1LB0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB---_1RD1RF_1RB0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_03 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_04 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_05 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_06 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_07 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_08 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_09 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_10 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RG0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LG0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_11 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RG0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LG0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_12 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RG0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LG0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11412_13 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_1RG0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_1LG0RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11412_14 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RF_1LB0LG_1LD0RB_1RC0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LF_1RB0RG_1RD0LB_1LC0LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
