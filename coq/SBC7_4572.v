(* SBC7_4572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4572_00 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD1LC_1LC1LA_1LF0RB_0RB0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4572_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD1LC_1LC1LA_1LF0RB_1RA0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4572_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LA0RE_1RA1RF_1RD0RD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4572_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LA1LD_1LF0LF_1RB0RF_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RA1RD_1RF0RF_1LB0LF_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4572_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RA_0RE0RE_1RC1LF_0LA---_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4572_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LE1LC_0LA0LF_0LC0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LB_1RE1RC_0RA0RF_0RC0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4572_06 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0RF1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4572_07 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0RF1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_4572_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1LG1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4572_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1RB1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4572_10 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_1RB1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4572_11 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RE_0RA1RC_1RF---_1LA0RA_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4572_12 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RE_1LA1RC_1RF---_1LA0RA_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_4572_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RF_1LA0LB_0LF0RA_0RA0LC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_4572_14 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RF_1LA0LB_0LF0RE_0RA0LC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.
