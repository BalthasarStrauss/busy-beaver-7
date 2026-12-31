(* SBC7_16582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16582_00 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16582_01 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_02 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0LC0LG_0RA---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0RC0RG_0LA---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_03 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0LC1LG_0RA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0RC1RG_0LA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_04 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0LC1LG_0RA0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0RC1RG_0LA0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_05 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0LC1RG_0RA0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0RC1LG_0LA0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_06 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0RB0LG_0RA---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0LB0RG_0LA---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_07 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0RB1LG_0RA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0LB1RG_0LA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_08 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0RF0LG_0RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0LF0RG_0LA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_09 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_0RF0LG_0RA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_0LF0RG_0LA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_10 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RC_1LC0LG_0RA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LC_1RC0RG_0LA0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_11 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RE_0RB0LG_0RA---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LE_0LB0RG_0LA---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16582_12 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RF0LD_1LE0RE_0RB1LG_0RA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RB_1LF0RD_1RE0LE_0LB1RG_0LA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16582_13 : ~halts (TM_from_str "1RB1RA_0LC1LD_0LF0RD_1RE0LC_1LF0LA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RD_0RF0LD_1LE0RC_1RF0RA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16582_14 : ~halts (TM_from_str "1RB1RA_0LC1LD_0RF1RD_0RE0LD_1LF1RC_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
