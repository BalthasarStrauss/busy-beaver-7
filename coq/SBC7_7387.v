(* SBC7_7387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1LB_1RB1RF_---0RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1RB_1LB1LF_---0LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1LB_1RB1RF_---0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1RB_1LB1LF_---0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_02 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1LB_1RB1RF_---0RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1RB_1LB1LF_---0LG_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7387_03 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1LB_1RC1RF_1LA0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1RB_1LC1LF_1RA0LE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_04 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_0RB1RF_---0RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_0LB1LF_---0LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_0RB1RF_---0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_0LB1LF_---0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_0RB1RF_---0RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_0LB1LF_---0LG_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_7387_07 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_1LC1RF_---0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_1RC1LF_---0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_08 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_1RB1RF_---0RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_1LB1LF_---0LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_09 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_1RB1RF_---0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_1LB1LF_---0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7387_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_1RB1RF_---0RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_1LB1LF_---0LG_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7387_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0RE1RA_1RC1RF_1LA0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0LE1LA_1LC1LF_1RA0LE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7387_12 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LE_1LE---_0RF1LB_0RC1RF_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RE_1RE---_0LF1RB_0LC1LF_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7387_13 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LE_1RA---_0RF1LB_0RC1RF_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RE_1LA---_0LF1RB_0LC1LF_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7387_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LE_1RA---_0RF1LB_0RC1RF_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RE_1LA---_0LF1RB_0LC1LF_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
