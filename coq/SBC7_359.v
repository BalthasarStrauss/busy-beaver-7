(* SBC7_359.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 359) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_00 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1LE1RF_1LF1RE_0LG1LB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1RE1LF_1RF1LE_0RG1RB_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1RE1RF_1LF1RE_0LG1LB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1LE1LF_1RF1LE_0RG1RB_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LE0RC_1LF1RE_0LG1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RE0LC_1RF1LE_0RG1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LE0RC_1LF1RE_1LD1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RE0LC_1RF1LE_1RD1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LE0RC_1LF1RE_1LG1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RE0LC_1RF1LE_1RG1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1RE0RC_1LF1RE_0LG1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1LE0LC_1RF1LE_0RG1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_359_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1RE0RC_1LF1RE_1LG1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1LE0LC_1RF1LE_1RG1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_359_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RF_0RE0RB_1LF1LC_1LG0LE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LF_0LE0LB_1RF1RC_1RG0RE_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_359_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RF_1LE0RB_1RF1LA_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LF_1RE0LB_1LF1RA_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_359_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LA_0LE0LG_1LC0RF_1RE1LD_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RA_0RE0RG_1RC0LF_1LE1RD_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_359_10 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LA_1RE1RG_1LB0RC_1LD1LB_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_359_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LF_0RE0LB_1LB1RA_0LC0RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_359_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LF_0RE0LB_1LF1RA_0LC0RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_359_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_0RE0LF_1LF0LB_0LC0RC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_0LE0RF_1RF0RB_0RC0LC_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_359_14 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_0RE0LF_1LF1RD_0LC0RC_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_0LE0RF_1RF1LD_0RC0LC_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
