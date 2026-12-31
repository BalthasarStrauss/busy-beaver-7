(* SBC7_9671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9671_00 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0RF---_0LD1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0LF---_0RD1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9671_01 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RB_0LA0RC_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LB_0RA0LC_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9671_02 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RB_0LA0RC_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LB_0RA0LC_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9671_03 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RB_0LA0RF_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LB_0RA0LF_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9671_04 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RB_0LA0RF_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LB_0RA0LF_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9671_05 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RG_0LA0RE_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LG_0RA0LE_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9671_06 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1LF_0LA---_0LG0RC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1RF_0RA---_0RG0LC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9671_07 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RD_1LA1LF_0LA0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LD_1RA1RF_0RA0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9671_08 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RD_1LA1LF_0LA0LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LD_1RA1RF_0RA0RG_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9671_09 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RD_1LA1RF_0LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LD_1RA1LF_0RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9671_10 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RE_0LA---_0LG0RC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LE_0RA---_0RG0LC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9671_11 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RE_0LA0LG_1LE0RC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LE_0RA0RG_1RE0LC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9671_12 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RE_0LA0LG_1LE1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LE_0RA0RG_1RE1LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9671_13 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RF_0LA0RA_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LF_0RA0LA_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9671_14 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RG_0LA0RA_0LD1LD_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LG_0RA0LA_0RD1RD_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
