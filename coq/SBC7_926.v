(* SBC7_926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_926_00 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LF0RB_0LE0RB_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RF0LB_0RE0LB_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_926_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LF1RE_0LE0RB_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LE_1RF1LE_0RE0LB_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_926_02 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RE_1LG0LE_1RA0RF_1RC1RD_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_926_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_0LE1LD_1RB1RA_0RE0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_926_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LC0RD_0LF1RE_1LF1RC_1RC0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RC0LD_0RF1LE_1RF1LC_1LC0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_926_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LC1LB_1LE0RE_1RF0LG_0LF1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RC1RB_1RE0LE_1LF0RG_0RF1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_926_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LC1LB_1LE0RE_1RF0LG_1RC1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RC1RB_1RE0LE_1LF0RG_1LC1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_926_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LD_0LF0RE_1RB1LD_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0RD_0RF0LE_1LB1RD_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_926_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RD_0LF0LE_0RF1LA_1RG1LC_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LD_0RF0RE_0LF1RA_1LG1RC_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110 d1=010 d1a=- *)
Lemma sbc7_926_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0RE0LD_1LF1RG_1LC0RE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_926_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RB1LE_0LF1LD_1LG0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_1LB1RE_0RF1RD_1RG0LG_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_926_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LB0LE_1LF1LC_0RC0RC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RB0RE_1RF1RC_0LC0LC_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_926_12 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LE0RB_1LA0LF_0LD0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LB_1RE0LB_1RA0RF_0RD0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_926_13 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LE0RG_0LA0LF_0RB0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_926_14 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LE1RA_1LF0LF_0LG0LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LB_1RE1LA_1RF0RF_0RG0RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.
