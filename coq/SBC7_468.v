(* SBC7_468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_468_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1RD_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1LD_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_468_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0LF1LC_0RB1RG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0RF1RC_0LB1LG_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_468_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_1LF1LC_1LA1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_1RF1RC_1RA1LD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_468_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_1LF1LC_1LB1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_1RF1RC_1RB1LD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_468_04 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_1LF1LC_1RE1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_1RF1RC_1LE1LD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_468_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE1LF_0LF0LC_1RG0LE_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE1RF_0RF0RC_1LG0RE_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_468_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1RD1LE_1RD0LF_0LE0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1LD1RE_1LD0RF_0RE0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_468_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1RD1LE_1RD0LF_0LE0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1LD1RE_1LD0RF_0RE0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_468_08 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1RD1LE_1RD0LF_0LE0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1LD1RE_1LD0RF_0RE0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_468_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1RD1LE_1RG0LF_0LE0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1LD1RE_1LG0RF_0RE0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_468_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_1RD1LE_1RD0LF_0LE0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RG_1LD1RE_1LD0RF_0RE0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_468_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RA_0LE1LD_1RF0LD_1RF1RB_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_468_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RA_0LE1LD_1RF0LD_1RF1RB_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_468_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RB_1RE1LD_1RC1LF_0RA0LD_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_468_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1RC1LE_1LF0LD_1LA0RG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1LC1RE_1RF0RD_1RA0LG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
