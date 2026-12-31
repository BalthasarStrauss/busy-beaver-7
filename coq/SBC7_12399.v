(* SBC7_12399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12399_00 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF1LG_0RF1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF1RG_0LF1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12399_01 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1RE1LF_0LB1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1LE1RF_0RB1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12399_02 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1RF1LF_0LB1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1LF1RF_0RB1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12399_03 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1RF1LG_0LB1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1LF1RG_0RB1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_12399_04 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1RF1LG_0RE1LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1LF1RG_0LE1RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12399_05 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RE0LD_1RE0LD_0LF0RA_1RA1LD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12399_06 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RE0RD_0RC1RC_0RF0LF_1LB---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12399_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RF0LD_0LE1LG_1LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1111 *)
Lemma sbc7_12399_08 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RF0LD_1LE1LG_0LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12399_09 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RF0LD_1LE1LG_1RF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_12399_10 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LA0LD_1LE1LG_0LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12399_11 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LA0LD_1LE1LG_1RF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12399_12 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LE0LD_0LC---_0LF0LG_1RE0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_1RE0RD_0RC---_0RF0RG_1LE0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_12399_13 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LE0LD_0LC---_0LF1LG_1RE0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_1RE0RD_0RC---_0RF1RG_1LE0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12399_14 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RD0LD_0LE1LG_1LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
