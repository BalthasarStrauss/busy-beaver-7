(* SBC7_7283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_00 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LD_1RD0LF_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RD_1LD0RF_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_01 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LG_0LF0LF_1LB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RG_0RF0RF_1RB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_02 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LG_0LF0LF_1RA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RG_0RF0RF_1LA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_03 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LG_0LF0RD_1RA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RG_0RF0LD_1LA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_04 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LG_1RB0LF_1LC1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RG_1LB0RF_1RC1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_05 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LG_1RD0LF_1LB1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RG_1LD0RF_1RB1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7283_06 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LG_1RD0LF_1RA1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RG_1LD0RF_1LA1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_7283_07 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RE_0LE0RB_1RG0LF_1LD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=011 *)
Lemma sbc7_7283_08 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RF_0LE0RD_0LF1LC_1RA0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=1 *)
Lemma sbc7_7283_09 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=1 *)
Lemma sbc7_7283_10 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011000 d1=011001 d1a=01 *)
Lemma sbc7_7283_11 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011000 d1=011001 d1a=01 *)
Lemma sbc7_7283_12 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=1 *)
Lemma sbc7_7283_13 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7283_14 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD1RB_0LE---_1RB1LF_0LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
