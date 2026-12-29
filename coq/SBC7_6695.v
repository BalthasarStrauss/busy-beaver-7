(* SBC7_6695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6695_00 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LB1RD_1RB0RE_1LF---_1LA1RA_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6695_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LE0RD_1LC1LA_0LF1RG_1RC1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6695_02 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6695_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LE1RD_0RB0LC_1RG1LF_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RE1LD_0LB0RC_1LG1RF_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6695_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LF1LD_0RE0LE_0RA0LB_1RE0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6695_05 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RD0LC_0LE0RA_1LF0RE_1RD0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6695_06 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RD0LD_1LC0LE_1LF0LF_1RA1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6695_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_1RE1LB_0LF1RA_1LD1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6695_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_1RA0LE_0LC1RF_0RD---_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6695_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_1RA0LE_0LC1RF_0RF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6695_10 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_1RA0LE_0LC1RF_0RF0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6695_11 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_1RA0LE_0LC1RF_1LE0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6695_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_1RF0LE_0LC1RF_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_6695_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LE0LD_1LC1RF_1RF0RD_0RC0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6695_14 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LF0LD_0LE---_1LF0LG_1RA1RE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
