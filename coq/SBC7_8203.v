(* SBC7_8203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_00 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RB---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LB---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RE---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LE---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8203_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1LA---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1RA---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RB---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LB---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8203_04 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RB---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LB---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RB---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LB---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RE---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LE---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8203_07 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RE---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LE---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RE---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LE---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RE_0RB---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LE_0LB---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_10 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RF_1RB---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LB---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8203_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RF_1RB---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LB---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RF_1RB---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LB---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8203_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_1RE---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_1LE---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8203_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_1RE---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_1LE---_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
