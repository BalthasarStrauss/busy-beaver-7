(* SBC7_4390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4390_00 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RB---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LB---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4390_01 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RE---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LE---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4390_02 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RE---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LE---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4390_03 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC1LD_0LE1LF_1LA0RA_1RG1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC1RD_0RE1RF_1RA0LA_1LG1LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4390_04 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0LE_1LE---_1LA1LF_0LA0LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0RE_1RE---_1RA1RF_0RA0RC_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4390_05 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4390_06 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RD_0LE1RF_1RF1LC_0LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LD_0RE1LF_1LF1RC_0RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4390_07 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RD_1RE0LC_0LB1LF_0LE0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LD_1LE0RC_0RB1RF_0RE0RA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4390_08 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RG_1LE0RB_0LA0LF_1LE---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LG_1RE0LB_0RA0RF_1RE---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4390_09 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RG_1LE0RB_0LA0LF_1LE---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LG_1RE0LB_0RA0RF_1RE---_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4390_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RF_0LE---_0LG1LA_0RB0RD_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4390_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RF_0LE---_0LG1LA_0RB0RD_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4390_12 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD0RB_1RE1RA_1LF0LA_---1LE_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4390_13 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD0RB_1RE1RA_1LF0LA_---1LE_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4390_14 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD0RE_1RE1LA_0RF---_1LC0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD0LE_1LE1RA_0LF---_1RC0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
