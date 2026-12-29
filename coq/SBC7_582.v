(* SBC7_582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_582_00 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF1LC_1RD0LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF1RC_1LD0RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_582_01 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF1LF_1RD0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF1RF_1LD0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_582_02 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF1RC_1RD0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF1LC_1LD0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_582_03 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_1LF1RC_1RD0LD_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_1RF1LC_1LD0RD_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_582_04 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1RD_1LB0LD_1LF0RG_1RE0LD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1LD_1RB0RD_1RF0LG_1LE0RD_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_582_05 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1RD_1LB0LD_1LF0RG_1RG0LD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1LD_1RB0RD_1RF0LG_1LG0RD_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_582_06 : ~halts (TM_from_str "1RB---_1LC0LA_1LF0RD_1RE0RD_0RC0LF_0LG0LC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RF0LD_1LE0LD_0LC0RF_0RG0RC_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_582_07 : ~halts (TM_from_str "1RB---_1LC0LA_1LG0RD_1RF0RE_1RF0LB_0RC0LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RG0LD_1LF0LE_1LF0RB_0LC0RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_582_08 : ~halts (TM_from_str "1RB---_1LC0LA_1RD1RD_1LF0RE_1RC0RE_1LG1LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LD1LD_1RF0LE_1LC0LE_1RG1RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_582_09 : ~halts (TM_from_str "1RB---_1LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_582_10 : ~halts (TM_from_str "1RB---_1LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_582_11 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_1LE1RG_1LC0LB_1LB0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_1RE1LG_1RC0RB_1RB0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_582_12 : ~halts (TM_from_str "1RB---_1LC0LA_1RF1LD_0LE0LB_0RF0LG_1LG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LF1RD_0RE0RB_0LF0RG_1RG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_582_13 : ~halts (TM_from_str "1RB---_1LC0LA_1RG0LD_0LE1LB_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LG0RD_0RE1RB_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_582_14 : ~halts (TM_from_str "1RB---_1LC0LA_1RG1RD_0LG1LE_1RE0LF_1LD1LF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LG1LD_0RG1RE_1LE0RF_1RD1RF_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.
