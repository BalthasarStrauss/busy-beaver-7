(* SBC7_765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_0LC1LC_1RB0LE_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_0RC1RC_1LB0RE_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_0LC1LC_1RB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_0RC1RC_1LB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_0LC1LC_1RB0LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_0RC1RC_1LB0RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_0LC1LC_1RG0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_0RC1RC_1LG0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_04 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_1LF1LC_1RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_1RF1RC_1LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LA_1LF1LC_1RB0LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RA_1RF1RC_1LB0RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_0RD0LF_0LC1LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_0LD0RF_0RC1RA_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_07 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_0RD0LF_0LC1LG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_0LD0RF_0RC1RG_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_08 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_1LC0LF_0LC1LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_1RC0RF_0RC1RA_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_09 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_1LC0LF_0LC1LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_1RC0RF_0RC1RA_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_765_10 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_1LF1LB_0RF1LA_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_1RF1RB_0LF1RA_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_765_11 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_1LF1LB_1RB1LA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_1RF1RB_1LB1RA_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_765_12 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_1LF1LB_1RB1LA_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_1RF1RB_1LB1RA_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_765_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LB_1LF1LB_1RB1LA_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RB_1RF1RB_1LB1RA_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_765_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LE_1LF1LC_1RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RE_1RF1RC_1LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
