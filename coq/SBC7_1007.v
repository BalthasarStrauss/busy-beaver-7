(* SBC7_1007.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1007) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1007_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RF_1LF0LE_0LD0RF_0RB1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LF_1RF0RE_0RD0LF_0LB1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1007_01 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_1LG0LE_0LD0LF_0RG1LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_1RG0RE_0RD0RF_0LG1RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1007_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_1LG0LE_0LD0RF_1RC0LA_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_1RG0RE_0RD0LF_1LC0RA_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1007_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LE_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD1RE_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RE_1RC0LC_1RF0RC_1RG0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_05 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0RB0LE_1RF0LF_1RA1LE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_06 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0RB1RE_1RF0LF_1RA1LE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_07 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RC0LE_0RE1LF_1LA0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_08 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RC0LE_0RF1LF_1LA0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_09 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RC0LE_1RA1LF_0LA0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_10 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RC0LE_1RA1LF_1LA0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1007_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RC0LE_1RF0LF_1RA1LE_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1007_12 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0LF_1RE1RF_0LB0RA_0RD0RG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1007_13 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RE_0LC1LC_1LF1RB_0LG1LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LE_0RC1RC_1RF1LB_0RG1RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1007_14 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RD_1LE0RG_0LC0LF_1RA0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
