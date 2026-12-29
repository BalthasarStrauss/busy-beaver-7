(* SBC7_1022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1022_00 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LG_1RE1RB_0LB1RF_0RA0LB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1022_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LG_1RE1RB_0LB1RF_1RA0LB_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1022_02 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LG_1RE1RB_0LB1RF_1RA0LB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1022_03 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RA_1LE1RF_0LB0LE_0RG0LB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1022_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RA_1LE1RG_0LB0RF_0RD0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1022_05 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RC_1LA1RC_0LF0LB_1LD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LC_1RA1LC_0RF0RB_1RD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1022_06 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RC_1LD1LE_0LG0LF_1LB0LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LC_1RD1RE_0RG0RF_1RB0RB_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1022_07 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RC_1LD1LE_0LG0LF_1LB0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LC_1RD1RE_0RG0RF_1RB0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1022_08 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RC_1LD1LE_0LG0LF_1LE0LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LC_1RD1RE_0RG0RF_1RE0RB_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1022_09 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_1LA1RE_0LC0RF_1LG1RF_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_1RA1LE_0RC0LF_1RG1LF_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1022_10 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RA_0LB1RE_0LG0RF_1LD1RC_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LA_0RB1LE_0RG0LF_1RD1LC_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1022_11 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_0LG0RE_0RC0LF_1LC0LD_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_0RG0LE_0LC0RF_1RC0RD_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1022_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1LG_1LE0LD_1LF0LG_1RC0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1RG_1RE0RD_1RF0RG_1LC0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1022_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LG0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RG0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1022_14 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0LB1RE_0LF0RC_1LG0LD_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0RB1LE_0RF0LC_1RG0RD_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
