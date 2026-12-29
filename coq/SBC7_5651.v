(* SBC7_5651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5651_00 : ~halts (TM_from_str "1RB0RD_1LC1RC_0LE0RD_1RA0RB_0LD1LF_0LG1LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5651_01 : ~halts (TM_from_str "1RB0RD_1LC1RC_0LE0RD_1RA0RB_0LD1LF_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=010110 d1a=01 *)
Lemma sbc7_5651_02 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RA0LD_0LE1LC_1LA1LF_---1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LA0RD_0RE1RC_1RA1RF_---1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5651_03 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LE0LF_1LG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5651_04 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LF---_1LG0LF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5651_05 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LA1RC_---0RE_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_06 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LA0RA_0LG0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RA0LA_0RG0LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_07 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LA0RA_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RA0LA_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_08 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LA0RA_1LG1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RA0LA_1RG1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_09 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LF0RA_0LG0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RF0LA_0RG0LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_10 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_0LF0RA_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_0RF0LA_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_11 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_1RC0RA_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_1LC0LA_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_12 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_1RC0RA_0LG0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_1LC0LA_0RG0LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_13 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_1RC0RA_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_1LC0LA_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5651_14 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_1RG0RA_0LB0RD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_1LG0LA_0RB0LD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.
