(* SBC7_2182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_2182_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LG_1RE---_0RF0RC_1RA0RG_0LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2182_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LB_1LE1RF_1RD1LE_1RA0RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2182_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LD_1LE0LF_---0LF_1LB0LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RD_1RE0RF_---0RF_1RB0RC_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2182_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LD_1LE0LF_---0LF_1LB1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RD_1RE0RF_---0RF_1RB1RG_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2182_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LD_1LE0LF_---1RC_1LB0LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RD_1RE0RF_---1LC_1RB0RC_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2182_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LD_1LE0RA_---0LF_1LB1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RD_1RE0LA_---0RF_1RB1RG_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2182_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LE_0LC---_1LF0LD_1LB0RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RE_0RC---_1RF0RD_1RB0LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2182_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LE_1LE---_1LE0LF_1LB0LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RE_1RE---_1RE0RF_1RB0RC_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2182_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LE_1LE---_1LE0LF_1LB1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RE_1RE---_1RE0RF_1RB1RG_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2182_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_0RE0LB_1RF1RC_0LC1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2182_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_0RE1LB_1RF1RC_0LC1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_2182_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_0RE1RE_1RA0RD_1LA1LC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2182_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_1RE0RC_1RB0RF_0LE1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_2182_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_1RE0RE_1RA0RD_1LC1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2182_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1RE_0LE0RA_1RF1LD_0RC0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
