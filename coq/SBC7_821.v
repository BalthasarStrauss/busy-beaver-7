(* SBC7_821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_821_00 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LC_1RE0LB_1LE0RF_1RB1RE_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD1RC_1LE0RB_1RE0LF_1LB1LE_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_821_01 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0LD_0RB1LE_0LF0LC_1LA0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0RD_0LB1RE_0RF0RC_1RA0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_821_02 : ~halts (TM_from_str "1RB---_1LC1LG_1LE1LD_1LE0RE_0LF0LC_1LA0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE1RD_1RE0LE_0RF0RC_1RA0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_821_03 : ~halts (TM_from_str "1RB---_1LC1LG_1LE1RD_0LA0RC_1RF1LG_1LB1RF_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE1LD_0RA0LC_1LF1RG_1RB1LF_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_821_04 : ~halts (TM_from_str "1RB---_1LC1LG_1LE1RD_1RF0LE_0LA0RF_1RC0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE1LD_1LF0RE_0RA0LF_1LC0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_821_05 : ~halts (TM_from_str "1RB---_1LC1LG_1LG0RD_0RE1LD_0LB0RF_1RC1RA_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_821_06 : ~halts (TM_from_str "1RB---_1LC1LG_1RB0RD_1LF1RE_0RD0LF_0LB1RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LB0LD_1RF1LE_0LD0RF_0RB1LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_821_07 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_0RD0RA_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_821_08 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_0RD0RA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_821_09 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_1RB0RA_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_821_10 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_1RB0RA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_821_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_1RB0RA_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_821_12 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_1RB0RF_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_821_13 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF1LG_0RD0RF_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_821_14 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
