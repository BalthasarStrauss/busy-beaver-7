(* SBC7_605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_605_00 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RE1RB_1RB1RF_0RA0RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_605_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RE1RB_1RB1RF_0RA0RG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_605_02 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0RC_1LE0RF_1RD1LA_0LG1LB_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RD0LC_1RE0LF_1LD1RA_0RG1RB_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_605_03 : ~halts (TM_from_str "1RB---_1LC0LF_0LE0RD_1RB1LC_1RD0LD_1RG0RF_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_605_04 : ~halts (TM_from_str "1RB---_1LC0LF_0LG0RD_0RB0LE_1LA0RG_0RG0LG_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RG0LD_0LB0RE_1RA0LG_0LG0RG_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_605_05 : ~halts (TM_from_str "1RB---_1LC0LF_0RB0RD_0RE1RD_1LE1LB_1LG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LB0LD_0LE1LD_1RE1RB_1RG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_605_06 : ~halts (TM_from_str "1RB---_1LC0LF_0RB0RD_0RE1RD_1LF1LB_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LB0LD_0LE1LD_1RF1RB_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_605_07 : ~halts (TM_from_str "1RB---_1LC0LF_0RB0RD_0RE1RD_1LF1LB_1LG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LB0LD_0LE1LD_1RF1RB_1RG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_605_08 : ~halts (TM_from_str "1RB---_1LC0LF_0RC1LD_1RE1LA_1RG1RF_1LB0RG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_605_09 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LB_0RF1LE_1RF0RD_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_605_10 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LD_1RE1LD_1LB0RC_0LB0LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LD0RD_1LE1RD_1RB0LC_0RB0RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_605_11 : ~halts (TM_from_str "1RB---_1LC0LF_0RE0LD_0RC1LG_1LF1RD_0LA0LB_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE0RD_0LC1RG_1RF1LD_0RA0RB_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_605_12 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_0LB1LA_1LF1RC_0LG1RC_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_0RB1RA_1RF1LC_0RG1LC_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_605_13 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_0LB1LA_1LF1RC_0LG1RC_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_0RB1RA_1RF1LC_0RG1LC_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_605_14 : ~halts (TM_from_str "1RB---_1LC0LF_0RF0RD_0RE1RD_1LE1LB_1LB0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LF0LD_0LE1LD_1RE1RB_1RB0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
