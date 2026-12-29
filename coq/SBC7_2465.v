(* SBC7_2465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_00 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_01 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_02 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RC1RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LC1LD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2465_03 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE---_1RF1LG_0RG1LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE---_1LF1RG_0LG1RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_04 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_0LE1RG_1RF1LC_0RC1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_0RE1LG_1LF1RC_0LC1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_05 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_06 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_07 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_08 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_09 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_10 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_11 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_12 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_13 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2465_14 : ~halts (TM_from_str "1RB0LD_0LB1LC_1LD0RD_0LE0RF_1RF1LG_0RC---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RB1RC_1RD0LD_0RE0LF_1LF1RG_0LC---_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
