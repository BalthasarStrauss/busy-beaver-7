(* SBC7_2463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2463_00 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD---_1RE1RE_1LF1RB_1LA0LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_0LD---_1LE1LE_1RF1LB_1RA0RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2463_01 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD---_1RE1RE_1LF1RB_1LA0LG_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_0LD---_1LE1LE_1RF1LB_1RA0RG_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2463_02 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD---_1RE1RE_1LF1RB_1LA0LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_0LD---_1LE1LE_1RF1LB_1RA0RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2463_03 : ~halts (TM_from_str "1RB0LD_0LB0RC_0RD1LG_1LE1RF_0LF0RA_1RC1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_04 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0LA_1LE1LG_1RF0RE_1LA1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0RA_1RE1RG_1LF0LE_1RA1LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_05 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE0RD_0RF1LG_1LA---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE0LD_0LF1RG_1RA---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_06 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE0RD_1RF1LG_0RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE0LD_1LF1RG_0LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_07 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE0RD_1RF1LG_0RC---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE0LD_1LF1RG_0LC---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_08 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE0RF_0RF1LG_1LA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE0LF_0LF1RG_1RA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_09 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE0RF_0RF1LG_1LA---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE0LF_0LF1RG_1RA---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_10 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE1LF_1RF1LG_0RC---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE1RF_1LF1RG_0LC---_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_11 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE1LF_1RF1LG_0RC---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE1RF_1LF1RG_0LC---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_12 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE1LF_1RF1LG_0RC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE1RF_1LF1RG_0LC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2463_13 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE1RF_1RF1LG_0RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE1LF_1LF1RG_0LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2463_14 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE1RF_1RF1LG_0RC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE1LF_1LF1RG_0LC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
