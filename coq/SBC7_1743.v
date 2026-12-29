(* SBC7_1743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1743_00 : ~halts (TM_from_str "1RB0LC_0LA0LF_1LD1RG_1RE0LF_1LA0RE_1LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RF_1RD1LG_1LE0RF_1RA0LE_1RC0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1743_01 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD1LG_0RE---_0RF0RD_1LB1RC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1743_02 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1743_03 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1743_04 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD0RD_1LE1RD_1LF1RC_1LC1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD0LD_1RE1LD_1RF1LC_1RC1RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_05 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC---_0RG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC---_0LG0LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_06 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC---_0RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC---_0LG1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_07 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC0RG_1RD0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC0LG_1LD0RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_08 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC0RG_1RD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC0LG_1LD1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_09 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC1RA_0RG0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC1LA_0LG0RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_10 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC1RA_0RG1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC1LA_0LG1RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_11 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1LC1RB_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1RC1LB_0LG1LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_12 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1RD1LC_0RG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1LD1RC_0LG0LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_1743_13 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_0LE1RF_1RD1LC_0RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_0RE1LF_1LD1RC_0LG1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_1743_14 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD1LB_1LE1RF_1LC---_0RG0LD_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD1RB_1RE1LF_1RC---_0LG0RD_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
