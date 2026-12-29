(* SBC7_825.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 825) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_825_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LA1LD_1LE0LC_1LF0RG_1RE0RD_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RA1RD_1RE0RC_1RF0LG_1LE0LD_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_825_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LC0RD_1LA1LE_0RF1RG_0RB1RE_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_825_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0RD_0RB1RE_0RD1RF_1LG0LF_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_825_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LD1LD_0LE0LC_0LF0RF_0RG1LG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_0LG1RG_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_825_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG1LA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG1RA_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_825_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0LF0RB_1LA1LD_1LB0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_0RF0LB_1RA1RD_1RB0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_825_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0RB0LC_0RD1LF_0LG0LA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_0LB0RC_0LD1RF_0RG0RA_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_825_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_0RA1LF_0LG0LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_0LA1RF_0RG0RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_825_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_0RD1LF_0LG0LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_0LD1RF_0RG0RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_825_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1RD_0RA0RE_1RF0RG_1RG0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_825_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_1LE0LC_0RE1RF_1LG0RE_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RG1RD_1RE0RC_0LE1LF_1RG0LE_1LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_825_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_1LE0LC_0RE1RF_1LG0RE_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RG1RD_1RE0RC_0LE1LF_1RG0LE_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_825_12 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1RE0LB_1RF1RA_1RG1RF_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_825_13 : ~halts (TM_from_str "1RB---_1LC1RB_0RB0LD_1RE0LB_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_825_14 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_1LE0LC_1LB0RG_1LB1RE_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LF1RD_1RE0RC_1RB0LG_1RB1LE_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
