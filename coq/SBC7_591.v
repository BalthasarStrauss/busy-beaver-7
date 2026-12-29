(* SBC7_591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_591_00 : ~halts (TM_from_str "1RB---_1LC0LD_0LE0LD_1RE1LC_1RF1RA_1RG1RF_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_591_01 : ~halts (TM_from_str "1RB---_1LC0LD_0LE0RB_0LC0RE_1RF1LG_0RG0LD_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE0LB_0RC0LE_1LF1RG_0LG0RD_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_591_02 : ~halts (TM_from_str "1RB---_1LC0LD_0LE0RD_1RA1LE_1RF0LD_1RG0RC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_591_03 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0LB1LD_0RF0RC_1RG1RC_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0RB1RD_0LF0LC_1LG1LC_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_591_04 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0LC1LB_1LF0RG_1LG1LA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0RC1RB_1RF0LG_1RG1RA_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_591_05 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0LC1LB_1LF0RG_1LG1LA_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0RC1RB_1RF0LG_1RG1RA_1LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_591_06 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0RE0RD_1RG1LF_0LG0LD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0LE0LD_1LG1RF_0RG0RD_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_591_07 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0RE0RD_1RG1LF_0LG1LC_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0LE0LD_1LG1RF_0RG1RC_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_591_08 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0RE0RD_1RG1LF_0LG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0LE0LD_1LG1RF_0RG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_591_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0RE0RD_1RG1LF_0LG1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_0LE0LD_1LG1RF_0RG1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_591_10 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LC0LC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_591_11 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_1RC0LC_1RE1RF_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_591_12 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LA_0LE0RE_1RF1LC_0RG0LD_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RF1RA_0RE0LE_1LF1RC_0LG0RD_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_591_13 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1LA_0LE0RE_1RF1LC_0RG0LD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RF1RA_0RE0LE_1LF1RC_0LG0RD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_591_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1RD_0RA0RE_1RF0RG_1RG0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
