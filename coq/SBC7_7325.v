(* SBC7_7325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7325_00 : ~halts (TM_from_str "1RB1LB_1LC1LG_0RF0LD_0LE0RD_1RC1LA_1LD0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_0LF0RD_0RE0LD_1LC1RA_1RD0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7325_01 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LD0LC_0LE0RG_1LF0LF_0LG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1RD0RC_0RE0LG_1RF0RF_0RG---_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7325_02 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LD1RC_1LE1LA_0LF0RE_1RF0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1RD1LC_1RE1RA_0RF0LE_1LF0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_7325_03 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LF0RD_1RC0RE_1RF1RD_1LA0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7325_04 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LB_1LE0RC_1RF1RE_1LA---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RB_1RE0LC_1LF1LE_1RA---_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7325_05 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LB_1LE0RC_1RF1RE_1LA---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RB_1RE0LC_1LF1LE_1RA---_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7325_06 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LB_1RE0RC_1RF1RE_1LA---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RB_1LE0LC_1LF1LE_1RA---_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7325_07 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LB_1RE0RC_1RF1RE_1LA---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RB_1LE0LC_1LF1LE_1RA---_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7325_08 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RE0RD_0RC1RC_1RF0LA_0LE---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7325_09 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RE0RD_1LF0RB_0LF0RD_0LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LE0LD_1RF0LB_0RF0LD_0RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7325_10 : ~halts (TM_from_str "1RB1LB_1LC1RB_---0LD_1RE0LA_0RF1RD_1RG1RF_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7325_11 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7325_12 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7325_13 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7325_14 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
