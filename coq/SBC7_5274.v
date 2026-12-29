(* SBC7_5274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RC_1LC1RF_0LC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LC_1RC1LF_0RC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RC_1LF0LG_0LB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LC_1RF0RG_0RB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RC_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LC_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5274_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RC_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LC_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RC_1RF0LF_0LC1LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LC_1LF0RF_0RC1RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RF_0LF0LG_0RB0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LF_0RF0RG_0LB0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RF_0LF0LG_0RB1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LF_0RF0RG_0LB1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RF_0RF0LG_0RB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LF_0LF0RG_0LB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RF_0RF0LG_1RB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LF_0LF0RG_1LB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5274_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RF_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LF_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5274_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RF_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LF_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LC---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RC---_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5274_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LC---_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RC---_0LG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5274_13 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LC---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RC---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5274_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0RG_1LC0LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE0LG_1RC0RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
