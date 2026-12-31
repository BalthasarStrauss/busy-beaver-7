(* SBC7_9689.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9689) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_00 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1LB_0LA---_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1RB_0RA---_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_01 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1LB_0LA---_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1RB_0RA---_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_02 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1LB_0LA---_0LG1RD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1RB_0RA---_0RG1LD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_03 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1LB_0LA0LE_1LG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1RB_0RA0RE_1RG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_04 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1LB_0LA1LC_0LG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1RB_0RA1RC_0RG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9689_05 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1RD_1LA---_0LA0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1LD_1RA---_0RA0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_9689_06 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD1RC_1LE0RA_1LG0LA_0RF0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9689_07 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD1RC_1LE0RA_1RB0LA_0RF0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_08 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1LE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9689_09 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE1LD_0LE1RA_0RF0LB_1LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE1RD_0RE1LA_0LF0RB_1RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9689_10 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RG0RD_1RE---_1LA0RB_1RA0LE_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_9689_11 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RG1LD_1LE0LC_1RA1RE_0RE1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1LA_1RE0LA_1RA0RG_0RD1LF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9689_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1LA_1RE0LA_1RA0RG_0RD1RC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9689_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_---1RD_1LE0RC_1LA1RB_1LG1LE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_---1LD_1RE0LC_1RA1LB_1RG1RE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
