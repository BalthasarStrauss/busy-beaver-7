(* SBC7_581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_581_00 : ~halts (TM_from_str "1RB---_1LC0LA_0RD0LD_1LB0LE_0RF0LG_1RG0LF_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_581_01 : ~halts (TM_from_str "1RB---_1LC0LA_0RD0RD_1LF1RE_0RC1RE_1LD1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0LD0LD_1RF1LE_0LC1LE_1RD1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_581_02 : ~halts (TM_from_str "1RB---_1LC0LA_0RD0RD_1LF1RE_0RC1RE_1LF1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0LD0LD_1RF1LE_0LC1LE_1RF1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_581_03 : ~halts (TM_from_str "1RB---_1LC0LA_1LD0LC_0LE0LB_1RF1LE_1RG0LG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RD0RC_0RE0RB_1LF1RE_1LG0RG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_581_04 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0LD_0LB0RG_1LF0RG_1RD1RC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE0RD_0RB0LG_1RF0LG_1LD1LC_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_581_05 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0RD_1LF1RE_0RC1RE_1LD1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE0LD_1RF1LE_0LC1LE_1RD1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_581_06 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0RD_1LF1RE_0RC1RE_1LF1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE0LD_1RF1LE_0LC1LE_1RF1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_581_07 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0RD_1RF0LC_1LD0LG_1RE0RF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE0LD_1LF0RC_1RD0RG_1LE0LF_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_08 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RF_1RD1LG_0RG0RD_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LF_1LD1RG_0LG0LD_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_09 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF0RD_1RD0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF0LD_1LD0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_10 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF0RD_1RD0LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF0LD_1LD0RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_11 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF0RG_1RD0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF0LG_1LD0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_12 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF0RG_1RD0LD_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF0LG_1LD0RD_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_13 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF0RG_1RD0LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF0LG_1LD0RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_581_14 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF1LB_1RD0LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF1RB_1LD0RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.
