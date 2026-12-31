(* SBC7_10685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_10685_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LB0LC_0RA0LC_1RA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RB0RC_0LA0RC_1LA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_10685_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LB0LC_0RA0LC_1RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RB0RC_0LA0RC_1LA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_10685_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LB0LC_0RA0LC_1RA1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RB0RC_0LA0RC_1LA1LG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1LA0LA_0RA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1RA0RA_0LA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1LA0LA_0RA1LG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1RA0RA_0LA1RG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1LA0LA_1LG1LF_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1RA0RA_1RG1RF_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1LF0LA_0RA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1RF0RA_0LA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1RB0LA_0RA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1LB0RA_0LA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1RB0LA_0RA1LG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1LB0RA_0LA1RG_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1RB0LA_0RA1LG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1LB0RA_0LA1RG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC---_1RB0LA_1LG1LF_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC---_1LB0RA_1RG1RF_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0LC_1LA0LA_0RA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0RC_1RA0RA_0LA0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0LC_1RB0LA_0RA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0RC_1LB0RA_0LA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0LE_1LA0LA_0RA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0RE_1RA0RA_0LA0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10685_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LC0LG_0LF0LA_0RA1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RC0RG_0RF0RA_0LA1RA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
