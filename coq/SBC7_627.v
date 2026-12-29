(* SBC7_627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_00 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_627_01 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LC_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RC_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_02 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LD_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RD_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_627_03 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LD_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RD_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_627_04 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB0LC_1RD1LF_0LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB0RC_1LD1RF_0RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_05 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1LA_1RD1LF_0LG0LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1RA_1LD1RF_0RG0RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_627_06 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1LA_1RD1LF_0LG1LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1RA_1LD1RF_0RG1RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_07 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1LA_1RD1LF_0LG1LD_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1RA_1LD1RF_0RG1RD_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_08 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1LB_1RD1LF_0LG1LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1RB_1LD1RF_0RG1RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1RC_1RD1LF_0LG0LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1LC_1LD1RF_0RG0RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_10 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1RC_1RD1LF_0LG1LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1LC_1LD1RF_0RG1RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_11 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1RE_1RD1LF_0LG1LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1LE_1LD1RF_0RG1RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_627_12 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RG0LC_1RF1LG_0RB0LA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LG0RC_1LF1RG_0LB0RA_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_627_13 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RG0LC_1RF1LG_0RB0LA_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LG0RC_1LF1RG_0LB0RA_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_627_14 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB0LA_1RD1LF_0LG1RC_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB0RA_1LD1RF_0RG1LC_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
