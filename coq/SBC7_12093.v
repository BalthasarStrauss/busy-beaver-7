(* SBC7_12093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12093_00 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_0LE0RA_1LC1LB_1LE0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_0RE0LA_1RC1RB_1RE0LA_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12093_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_0LE1RB_1LC1LB_1LE0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_0RE1LB_1RC1RB_1RE0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12093_02 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_1LE0RA_0LC0LB_0RD0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_1RE0LA_0RC0RB_0LD0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12093_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF1LD_1LE0RA_0LC0LB_0RF0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF1RD_1RE0LA_0RC0RB_0LF0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12093_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_---0LD_0LE1LD_1RA1RG_0LC0RE_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12093_05 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LF0LD_0RA1LE_1LC0LC_1RB0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RF0RD_0LA1RE_1RC0RC_1LB0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12093_06 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LF0LD_0RA1LE_1LC0LC_1RB0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RF0RD_0LA1RE_1RC0RC_1LB0RG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12093_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LF0LD_0RA1LE_1LC0LC_1RB1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RF0RD_0LA1RE_1RC0RC_1LB1RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100110 d1a=11 *)
Lemma sbc7_12093_08 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA1LD_1LE1LE_0LC0RB_0RG0RD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12093_09 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_0RC0LE_1LF1LG_1RA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_0LC0RE_1RF1RG_1LA0LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_12093_10 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_1RE0LC_1LD0LG_1LE0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RF0RD_1LE0RC_1RD0RG_1RE0LF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12093_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RE1LD_1LC0LD_---0RA_0LB0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12093_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RE1LD_1LC0LD_---0RA_0LD0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12093_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RE1LD_1LC0LD_---0RA_1RB0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12093_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RG0LD_0LE1LD_1RA0RB_0LC0RE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
