(* SBC7_1464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_00 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0LE0RA_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LG_0RE0LA_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0LE0RA_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LG_0RE0LA_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1464_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1464_03 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0LE0RE_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LG_0RE0LE_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_0LB1LA_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1464_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_0LF1LA_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_0LF1LF_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_0RB1LE_0LA0LD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_0RB1LF_0LA0LD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_1LA0LD_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_1LA1LA_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_1LA1LF_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_1LC1LA_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1464_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0RE---_1LD1LA_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
