(* SBC7_7384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_7384_00 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD0RE_0RC1RD_1LF1RD_1LG1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD0LE_0LC1LD_1RF1LD_1RG1RB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7384_01 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD1RE_0RE---_1RF0RE_0LG0RC_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD1LE_0LE---_1LF0LE_0RG0LC_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7384_02 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD0LG_1RF0RE_0RD---_0RB0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7384_03 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD1LD_0LF0RE_0RF---_1LG0RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD1RD_0RF0LE_0LF---_1RG0LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7384_04 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD1LD_0LF0RE_0RF---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD1RD_0RF0LE_0LF---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7384_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD0RB_1RE1LD_1RF0RC_1RA0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7384_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD1RB_1RE0RB_0RF0RE_1LB1RD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7384_07 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7384_08 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1LE0RE_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1RE0LE_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7384_09 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1LE0RE_0LF1RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1RE0LE_0RF1LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7384_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD---_1LE0RE_0LF1RB_1RG1LD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD---_1RE0LE_0RF1LB_1LG1RD_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7384_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7384_12 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0LE_1RE1LD_1LF0RC_0LB0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0RE_1LE1RD_1RF0LC_0RB0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7384_13 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RA_1LF1RE_1RC0LC_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LA_1RF1LE_1LC0RC_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7384_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD0RA_1LF1RE_1RC0RB_0LB0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD0LA_1RF1LE_1LC0LB_0RB0RF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
