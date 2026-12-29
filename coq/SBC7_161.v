(* SBC7_161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_161_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RA0RD_1RE1LF_0RF1RB_1LG1LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LA0LD_1LE1RF_0LF1LB_1RG1RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_161_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RA1LD_1LE0LC_1RF1RE_0RG0LE_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_161_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RA1LD_1LE0LC_1RF1RE_0RG1RF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_03 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1RA_1LF1RG_0LC0RD_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_04 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1RA_1LF1RG_0LC0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_05 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF0RC_1LC0LA_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF0LC_1RC0RA_1LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_06 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF0RC_1LC0LA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF0LC_1RC0RA_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_07 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF0RG_1LC0LA_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF0LG_1RC0RA_1LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_08 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF0RG_1LC0LA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF0LG_1RC0RA_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_09 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF1LD_0RE0LA_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF1RD_0LE0RA_1LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_161_10 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LF_1LE0RD_1RE0LF_1LG0RC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RF_1RE0LD_1LE0RF_1RG0LC_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_161_11 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0RE_0LE0LD_1RG1LF_1LD1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0LE_0RE0RD_1LG1RF_1RD1RA_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_161_12 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_0RE0LG_1LF0RF_0LC1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RE_0LE0RG_1RF0LF_0RC1LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_161_13 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_0RE0LG_1LF1LC_0LC0RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RE_0LE0RG_1RF1RC_0RC0LD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_161_14 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
