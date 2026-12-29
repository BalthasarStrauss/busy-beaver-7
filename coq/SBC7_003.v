(* SBC7_003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_00 : ~halts (TM_from_str "1RB---_0LC1LF_0RG0LD_0LE0RF_1LF1LB_1LA0RG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0LG0RD_0RE0LF_1RF1RB_1RA0LG_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_01 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_02 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1RC_1RC1LB_1LD0RD_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1LC_1LC1RB_1RD0LD_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE0LD_1LB1RF_0RG0LB_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_04 : ~halts (TM_from_str "1RB---_0LC1RA_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_003_05 : ~halts (TM_from_str "1RB---_0LC1RB_0LF0RD_0RE0LG_1LF0RF_1LG1LA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0RF0LD_0LE0RG_1RF0LF_1RG1RA_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_06 : ~halts (TM_from_str "1RB---_0LC1RB_1LF0RD_1RE0LC_1LD1RB_1LD0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RF0LD_1LE0RC_1RD1LB_1RD0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_003_07 : ~halts (TM_from_str "1RB---_0LC1RC_0RD1RC_1LD1LE_0LF0LG_1LA0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_003_08 : ~halts (TM_from_str "1RB---_0LC1RC_0RF1RD_0LE0LG_1LC1LD_1LE0RB_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0LF1LD_0RE0RG_1RC1RD_1RE0LB_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_003_09 : ~halts (TM_from_str "1RB---_0LC1RD_1LD1RC_0RE0RB_1LF0LA_0LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RD1LC_0LE0LB_1RF0RA_0RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_003_10 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_0RE0LF_1RG1RA_0LC0RB_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_11 : ~halts (TM_from_str "1RB---_0LC1RE_0RD0LB_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_12 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_13 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_003_14 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE0LG_0RF0LB_1LB0RB_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE0RG_0LF0RB_1RB0LB_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
