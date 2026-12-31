(* SBC7_9695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC0LG_0LA---_1LB0RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC0RG_0RA---_1RB0LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9695_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC0LG_0LA---_1LB0RB_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC0RG_0RA---_1RB0LB_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC0LG_0LA0RB_1LB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC0RG_0RA0LB_1RB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_03 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC0RB_0LA0RB_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC0LB_0RA0LB_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC0RD_0LA---_0LG0RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC0LD_0RA---_0RG0LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC0RD_0LA---_0LG1LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC0LD_0RA---_0RG1RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1LE_0LA0RB_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1RE_0RA0LB_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_07 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1LF_0LA---_0LG0RB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1RF_0RA---_0RG0LB_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9695_08 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1RD_1LA---_0LA0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1LD_1RA---_0RA0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1RD_0RC1RE_0LA---_0LG0RB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1LD_0LC1LE_0RA---_0RG0LB_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9695_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_1LE0RC_1LA1LF_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1LB1RA_1RE0LC_1RA1RF_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9695_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_1LE0RC_1LA1RC_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1LB1RA_1RE0LC_1RA1LC_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9695_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LA_1RE---_1LA0RG_0RG1RE_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9695_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1LC_1LE0RC_1LA1LF_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1LB1RC_1RE0LC_1RA1RF_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9695_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RB1RD_0RE---_1LF1RG_0LA1LD_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
