(* SBC7_826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_826_00 : ~halts (TM_from_str "1RB---_1LC1RB_0RG1LD_1LE0LC_0LF0RG_1RC0LA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LG1RD_1RE0RC_0RF0LG_1LC0RA_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_826_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LA1LD_1LB1LE_1RG1LF_0LD0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RA1RD_1RB1RE_1LG1RF_0RD0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B D E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_826_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_0RB0LG_1LF0LC_1LG1RD_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_0LB0RG_1RF0RC_1RG1LD_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LA0RB_0LF1LF_1LD0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RA0LB_0RF1RF_1RD0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RE0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LE0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RE0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LE0RB_1LA1LF_1LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RE0LB_1RA1RF_1RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LE0RB_1LA1LF_1LD0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RE0LB_1RA1RF_1RD0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_08 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_1LG0RB_1LA1LF_1LD0LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_1RG0LB_1RA1RF_1RD0RG_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_826_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LG0RD_0LG0LE_1RF0LG_0RB0LA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RG0LD_0RG0RE_1LF0RG_0LB0RA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_826_10 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE0LC_1LF0RG_1RE0LA_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE0RA_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_826_11 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE0LC_1LF0RG_1RE0LA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE0RA_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_826_12 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE0LC_1LF0RG_1RE1LA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE1RA_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_826_13 : ~halts (TM_from_str "1RB---_1LC1RB_1RB1LD_1LE0LC_1LF0RG_1RE1LA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE1RA_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_826_14 : ~halts (TM_from_str "1RB---_1LC1RB_1RC0LD_0LB1RE_0RF1RA_0RG0LB_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.
