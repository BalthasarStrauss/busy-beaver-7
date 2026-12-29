(* SBC7_212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_212_00 : ~halts (TM_from_str "1RB---_0LC1LB_1RF0LD_0RE1RF_1LB0RF_0RG0RA_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_212_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RF0RD_0LE1RG_1LB0RF_0RD0RA_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_212_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RF1RD_1RE0RF_0LB0LB_1RG0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_212_03 : ~halts (TM_from_str "1RB---_0LC1LC_0LD0RC_1RE1LG_0RF0LC_1LC1RB_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RD0LC_1LE1RG_0LF0RC_1RC1LB_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_212_04 : ~halts (TM_from_str "1RB---_0LC1LC_0RD1RC_1LD1LE_0LF0LG_1LA0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_212_05 : ~halts (TM_from_str "1RB---_0LC1LC_0RE0LD_1LB1LG_1RF0LB_1LC0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0LE0RD_1RB1RG_1LF0RB_1RC0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_212_06 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RC0LE_0LF0RA_1RB1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_212_07 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RC0LE_0LF0RA_1RD1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_212_08 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RC0LE_0LF0RF_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_212_09 : ~halts (TM_from_str "1RB---_0LC1LC_1LF1LD_1RE1LG_0RC0LF_0LD0RD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_212_10 : ~halts (TM_from_str "1RB---_0LC1LC_1RE0LD_1LB1LE_0RF0LG_0RG0RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1LE0RD_1RB1RE_0LF0RG_0LG0LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_212_11 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LB0RE_0RF0LF_0RG0RA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_212_12 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LB0RE_0RF1RB_0RG0RA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_212_13 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LB0RE_0RF1RB_0RG1RA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_212_14 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LC0RE_0RF0LA_1RB1RG_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
