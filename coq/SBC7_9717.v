(* SBC7_9717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_00 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LA1RD_0RE---_1LC0RC_0LG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_0RA1LD_0LE---_1RC0LC_0RG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_01 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LA1RD_0RE---_1LC0RC_0LG1LC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_0RA1LD_0LE---_1RC0LC_0RG1RC_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9717_02 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LA1RD_0RE0LC_1LC1RB_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_0RA1LD_0LE0RC_1RC1LB_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_03 : ~halts (TM_from_str "1RB1LF_0LC1LF_0RD1RC_1LE1RB_0LA---_0LG0RC_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_0LD1LC_1RE1LB_0RA---_0RG0LC_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_04 : ~halts (TM_from_str "1RB1LF_0LC1LF_0RD1RC_1LE1RB_0LA---_0LG0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RF_0LD1LC_1RE1LB_0RA---_0RG0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9717_05 : ~halts (TM_from_str "1RB1LF_0LC1LG_0LA1RD_0RE0LB_1LC0RF_1RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0RA1LD_0LE0RB_1RC0LF_1LD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9717_06 : ~halts (TM_from_str "1RB1LF_0LC1LG_0LA1RD_0RE1LB_1LC0RF_1RD0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0RA1LD_0LE1RB_1RC0LF_1LD0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9717_07 : ~halts (TM_from_str "1RB1LF_0LC1LG_0LE1RD_0RE0RB_1LF1RA_0LA0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_08 : ~halts (TM_from_str "1RB1LF_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9717_09 : ~halts (TM_from_str "1RB1LF_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_10 : ~halts (TM_from_str "1RB1LF_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_11 : ~halts (TM_from_str "1RB1LF_0LC1LG_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9717_12 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LE1RD_0RC0LE_0LA0RA_0LD0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1RE1LD_0LC0RE_0RA0LA_0RD0LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9717_13 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LE1RD_0RC0LE_0LA0RA_0RB1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1RE1LD_0LC0RE_0RA0LA_0LB1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9717_14 : ~halts (TM_from_str "1RB1LF_0LC1LG_1LE1RD_0RC0LE_0LA0RF_1LB0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RG_1RE1LD_0LC0RE_0RA0LF_1RB0LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
