(* SBC7_6241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6241_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LF1RD_0RF0LE_---0LC_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0RF1LD_0LF0RE_---0RC_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_6241_01 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RE_1RA0LB_0RG---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LE_1LA0RB_0LG---_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_6241_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RE_1RA0LB_0RG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LE_1LA0RB_0LG---_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_6241_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RE_1RA0LB_0RG---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LE_1LA0RB_0LG---_1LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6241_04 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RE_1RA0LB_1RG---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LE_1LA0RB_1LG---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6241_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RB1LC_1LE0RE_1RA0LB_1RG---_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_0LB1RC_1RE0LE_1LA0RB_1LG---_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6241_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LA0RC_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6241_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LB1RC_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6241_08 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LB1RC_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6241_09 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LD0RD_0LE0RE_1RF1LG_0RC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6241_10 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LD1LD_1LE1RE_1LA1LG_1RB1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1RD1RD_1RE1LE_1RA1RG_1LB1LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6241_11 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1RD_0RG0RC_0LF1RB_1RF1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_6241_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LF0RB_1LE0RG_0LB---_1LG0RA_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RD_1RF0LB_1RE0LG_0RB---_1RG0LA_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6241_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1RG_1LC0LF_0RA1RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6241_14 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1RG_1LC1RB_0RA---_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
