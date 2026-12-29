(* SBC7_087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 87) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_00 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RG_0LC0LE_0RD0RA_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LG_0RC0RE_0LD0LA_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_01 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RG_0LC0LE_0RD0RA_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LG_0RC0RE_0LD0LA_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_02 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RG_0LC0LE_0RD1LD_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LG_0RC0RE_0LD1RD_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_087_03 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_0LC1LA_1LF0RE_1LG1RB_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_0RC1RA_1RF0LE_1RG1LB_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_04 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0RC_1RE1LF_0RB---_0LG0LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RD0LC_1LE1RF_0LB---_0RG0RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_05 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_087_06 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC0RA_0RF0LD_1LE1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_087_07 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC0RE_1RF1LB_1RG0RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_087_08 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0LE1LA_1RF1LG_0RB0LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0RE1RA_1LF1RG_0LB0RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1LA_1RD1LF_0LG0LD_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LB1RA_1LD1RF_0RG0RD_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_10 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RG1LC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0LD_0LG1RC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_11 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB0LC_1RD1LF_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB0RC_1LD1RF_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_12 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB0LC_1RD1LF_0RG0LA_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB0RC_1LD1RF_0LG0RA_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_087_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LB_1RG1LE_0LF0RB_0LD0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_087_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LG_1LF0RA_0RC0RD_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
