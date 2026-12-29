(* SBC7_2464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_00 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RD_0LE1RF_1RF1LG_0RC---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LD_0RE1LF_1LF1RG_0LC---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2464_01 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RE_0LE---_1RF1LG_0RG0LC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LE_0RE---_1LF1RG_0LG0RC_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_02 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LD_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_03 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_04 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LF_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_05 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RF_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LF_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_06 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE---_0RF1LG_1LA0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE---_0LF1RG_1RA0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_07 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE1RG_0RF1LC_1LA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE1LG_0LF1RC_1RA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_08 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_0LE1RG_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_0RE1LG_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2464_09 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RG_0LE---_1RF1LG_0RG1LC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LG_0RE---_1LF1RG_0LG1RC_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2464_10 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1LF_0LE---_1RF1LG_0RG1LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1RF_0RE---_1LF1RG_0LG1RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_11 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_12 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RB_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_13 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LB_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RB_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2464_14 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LB_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RB_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
