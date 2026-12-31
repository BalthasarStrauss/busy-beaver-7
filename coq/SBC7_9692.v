(* SBC7_9692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9692_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0LD_1LC0RE_0RB1LA_1LG---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0RD_1RC0LE_0LB1RA_1RG---_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9692_01 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RB_0RE---_1RA1RF_1LE0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9692_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RB_0RE---_1RA1RF_1LE0RG_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9692_03 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RB_0RE1LG_1LB0RC_0LE---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LB_0LE1RG_1RB0LC_0RE---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9692_04 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RB_0RE1LG_1LB0RC_0LE---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LB_0LE1RG_1RB0LC_0RE---_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9692_05 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RB_0RE1LG_1LB0RC_1RD---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LB_0LE1RG_1RB0LC_1LD---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9692_06 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_0RE1LG_1LB1RB_0LE---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_0LE1RG_1RB1LB_0RE---_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9692_07 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_0RE1LG_1LB1RB_0LE---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_0LE1RG_1RB1LB_0RE---_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9692_08 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_0RE1LG_1LB1RB_1RD---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_0LE1RG_1RB1LB_1LD---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9692_09 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_1LE0RC_0LA---_0LG0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_1RE0LC_0RA---_0RG0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9692_10 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_1LE0RC_0LA---_0LG0RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_1RE0LC_0RA---_0RG0LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9692_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_1LE0RC_0LA---_0LG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_1RE0LC_0RA---_0RG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9692_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_1LE0RC_0LA---_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_1RE0LC_0RA---_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9692_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_1LE0RC_0LA---_0LG1LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_1RE0LC_0RA---_0RG1RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9692_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0RC_1LE0RC_0LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0LC_1RE0LC_0RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
