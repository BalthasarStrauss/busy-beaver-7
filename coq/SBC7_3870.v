(* SBC7_3870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_00 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_1RE0LA_0RB1LA_1LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_1LE0RA_0LB1RA_1RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_01 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_1RE0LA_0RB1LA_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_1LE0RA_0LB1RA_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_1RE0LA_0RB1LA_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_1LE0RA_0LB1RA_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_03 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LF_0LE0RA_1RB1LC_1RG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RF_0RE0LA_1LB1RC_1LG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_04 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LF_0LE0RA_1RB1LC_1RG---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RF_0RE0LA_1LB1RC_1LG---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_05 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LG_1RE0LA_0RB1LA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RG_1LE0RA_0LB1RA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_06 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LG_1RE0LA_0RB1LA_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RG_1LE0RA_0LB1RA_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3870_07 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RA_0LE0RG_1RF0LF_0RC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3870_08 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RA_1RE0RG_---1LA_1RB1LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_09 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RB_0LE0RA_1RB1LC_1LG---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LB_0RE0LA_1LB1RC_1RG---_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_10 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RB_0LE0RA_1RB1LC_1LG0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LB_0RE0LA_1LB1RC_1RG0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3870_11 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RB_0LE0RA_1RB1LC_1LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LB_0RE0LA_1LB1RC_1RG0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3870_12 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RF_0LE---_1RB0LB_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3870_13 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RF_0LE---_1RB0LB_0RG1RA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3870_14 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RF_0LE---_1RB0LB_0RG1RE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
