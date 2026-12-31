(* SBC7_12355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12355_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_0RE---_1RF1LB_0RB0LA_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB0RA_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_01 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC0LB_0RF0RA_1LE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC0LD_0RF0RA_1LE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_03 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC1LE_0RF0RA_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC1LE_0RF0RA_1RA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_05 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC1RB_0RF0RA_1RA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_06 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE0LD_1LC1RD_0RF0RA_1RA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12355_07 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12355_08 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE1LD_0RD0LB_0RF0RA_1RA---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12355_09 : ~halts (TM_from_str "1RB1RG_1LC0RC_0LE1RD_1RF1LE_0LD0RF_0RA1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12355_10 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB0RD_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB0LD_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12355_11 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA0LD_1LE---_0LF0LF_0LB1RD_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0LA0RD_1RE---_0RF0RF_0RB1LD_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12355_12 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA0LD_1LE---_1RE0LF_0LB1RD_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0LA0RD_1RE---_1LE0RF_0RB1LD_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12355_13 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA0LD_1LE1LA_0LF0LF_0LB0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_0LA0RD_1RE1RA_0RF0RF_0RB0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12355_14 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RA0LD_1LE1LF_0RF0RC_1RA0LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
