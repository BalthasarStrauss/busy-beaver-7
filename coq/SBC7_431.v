(* SBC7_431.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 431) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_431_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0LA_1RB1LF_0LG1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_0RE0RA_1LB1RF_0RG1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_431_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0LA_1RB1LF_0LG1LD_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_0RE0RA_1LB1RF_0RG1RD_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_431_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0RG_1RB1LF_0LG0LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_0RE0LG_1LB1RF_0RG0RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_431_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_1LE0RF_0RC1LF_1LG0LD_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_1RE0LF_0LC1RF_1RG0RD_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_431_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_1LE0RF_0RC1LF_1LG0LD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_1RE0LF_0LC1RF_1RG0RD_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_431_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RD_0LE0RA_1RB0LF_1LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LD_0RE0LA_1LB0RF_1RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_431_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RD_0LE0RA_1RB0LF_1LG0RE_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LD_0RE0LA_1LB0RF_1RG0LE_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_431_07 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RG_0LE0RG_1RA0LF_1LD0LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_431_08 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RA_1RB0LF_1LG0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LA_1LB0RF_1RG0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_431_09 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RA_1RB0LF_1LG0RE_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LA_1LB0RF_1RG0LE_1RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_431_10 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_431_11 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_431_12 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_431_13 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_431_14 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LG_1RE1LF_1LF0RG_1RA0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
