(* SBC7_9629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1LE_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1RE_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_02 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG1RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG1LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_03 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE0RE_0LB1RC_0LG1LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD---_1RE0LE_0RB1LC_0RG1RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_04 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE1RG_0LB0RC_0RA1LC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_9629_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1RE0RF_1LD0RB_0LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_9629_06 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1RE0RF_1LD0RB_0LG1RG_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_9629_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1RE1RF_1LD0RB_0LG1RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_9629_08 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1RE1RF_1LD0RB_0LG1RG_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE0RE_0LB0RE_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE0LE_0RB0LE_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE0RE_0LB1LC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE0LE_0RB1RC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9629_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC1LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_12 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE0RE_0LB1RC_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE0LE_0RB1LC_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9629_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9629_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
