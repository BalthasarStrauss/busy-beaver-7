(* SBC7_7393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1LG_1RE---_1LF0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB1LG_1RE---_1LF0RF_0RB0LF_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7393_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD1LD_0LA1RE_0RD1RF_0RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7393_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD1LD_0LA1RE_0RD1RF_0RB0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7393_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD---_1RE1LG_1RF0RF_0RG0LB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD---_1LE1RG_1LF0LF_0LG0RB_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LD_1LA0LB_0RF0LG_1LB1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RD_1RA0RB_0LF0RG_1RB1LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LD_1LA0LB_0RF1RG_1LB1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RD_1RA0RB_0LF1LG_1RB1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7393_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LG_1LA0RF_1RD---_0RG0LC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RG_1RA0LF_1LD---_0LG0RC_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LB_0RF0LG_1LB1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RB_0LF0RG_1RB1LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LB_0RF1LG_1LB1RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RB_0LF1RG_1RB1LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7393_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LB_0RF1RG_1LB1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RB_0LF1LG_1RB1LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7393_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RB_0RE0LD_1RF0RG_0LE1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_7393_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RD_1LA0RG_1RF1LB_---1RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LD_1RA0LG_1LF1RB_---1LG_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7393_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_0RF---_1LB1RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_0LF---_1RB1LG_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7393_14 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA0LB_0RF0LG_1LB1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA0RB_0LF0RG_1RB1LE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
