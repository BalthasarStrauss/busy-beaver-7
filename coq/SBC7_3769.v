(* SBC7_3769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3769_00 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LD_1LF0RC_0LG0RC_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RD_1RF0LC_0RG0LC_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3769_01 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LD_1LF0RC_0LG1LD_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RD_1RF0LC_0RG1RD_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3769_02 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LD_1LF0RC_0LG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RD_1RF0LC_0RG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3769_03 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LD_1LF0RC_0LG1RD_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RD_1RF0LC_0RG1LD_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3769_04 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LE_1LF0RC_0LG0RC_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RE_1RF0LC_0RG0LC_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3769_05 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LE_1LF0RC_0LG1LD_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RE_1RF0LC_0RG1RD_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3769_06 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LE_1LF0RC_0LG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RE_1RF0LC_0RG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3769_07 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LE_1LF0RC_0LG1RD_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RE_1RF0LC_0RG1LD_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3769_08 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LF_1LF0RC_0LG0RC_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RF_1RF0LC_0RG0LC_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3769_09 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LF_1LF0RC_0LG1LD_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RF_1RF0LC_0RG1RD_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3769_10 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1RD_0RE1LF_1LF1RD_0LG0RC_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RA1LD_0LE1RF_1RF1LD_0RG0LC_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3769_11 : ~halts (TM_from_str "1RB0LF_0LC---_0LD0LB_1LE1LG_1LF0RG_0RE1LA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RD0RB_1RE1RG_1RF0LG_0LE1RA_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3769_12 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RD_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3769_13 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RD1RE_0RA0RF_1LG0RD_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3769_14 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RD1RE_0RA0RG_0LF1RA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
