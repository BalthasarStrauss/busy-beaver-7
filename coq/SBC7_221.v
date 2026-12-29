(* SBC7_221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_221_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RA1LD_1LE0LC_1RF1RE_0RG0LG_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_221_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1LF_1LC1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_221_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_221_03 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1RA_1LF1RG_0LC0RD_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_221_04 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF1LD_0RE0LA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF1RD_0LE0RA_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_221_05 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LF_1LE0RD_1RC0LF_1LG0RC_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RF_1RE0LD_1LC0RF_1RG0LC_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_221_06 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0RD_1RE1LF_0RF1RB_1LG1LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0LD_1LE1RF_0LF1LB_1RG1RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_221_07 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0RF_1LE1LA_0LF0LE_1RG1LD_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0LF_1RE1RA_0RF0RE_1LG1RD_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_221_08 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC1RG_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC1LG_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_221_09 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC1RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC1LG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_221_10 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LF_0RE1LA_1LF1RG_0LC0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_221_11 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_0LE0LA_0LC1RF_0RG0LD_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RG_0RE0RA_0RC1LF_0LG0RD_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_221_12 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_1RE1RA_1RF0RG_1LB0RD_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_221_13 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_1RE1RA_1RF0RG_1LG0RD_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_221_14 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
