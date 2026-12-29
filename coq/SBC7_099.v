(* SBC7_099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 99) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_099_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0RD_0LC1LD_1RF1LD_0RA0RF_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_099_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0RD_0RB1LC_1LF0LB_1RB0RD_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_03 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1RD_0RB0LC_1RD1LF_0LD1LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1LD_0LB0RC_1LD1RF_0RD1RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_099_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1RD_1LE0LC_0RG0LF_1LD1LG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1LD_1RE0RC_0LG0RF_1RD1RG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_099_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0RD_1RB1LE_0LC1RA_1LG0RB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_099_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_0LE1LD_1LF1LA_0LC0RD_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_0RE1RD_1RF1RA_0RC0LD_0LF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_07 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE1LG_1LF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE1RG_1RF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_099_08 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_0LE1RE_1LF0LE_1RB0RC_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_099_09 : ~halts (TM_from_str "1RB---_1LC0RG_0RC1LD_1LE0RF_1RE1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_10 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LD_1LE1LG_1RF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD0RD_1RE1RG_1LF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_099_11 : ~halts (TM_from_str "1RB---_1LC0RG_0RE1LD_1LE1LF_1RD1RC_0LC1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE1RD_1RE1RF_1LD1LC_0RC1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_12 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE0RF_1LF1LC_1RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE0LF_1RF1RC_1LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_0LC1LC_1RB0LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_0RC1RC_1LB0RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_099_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_0LC1LC_1RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_0RC1RC_1LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
