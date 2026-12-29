(* SBC7_7758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7758_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_1RA0RB_0LG0LF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7758_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_1RA0RB_1LG0LF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7758_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RG_1RB1LD_0RF0RB_0RC0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7758_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD1LG_1RB1LD_0RF0RB_0LC0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7758_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD1RF_1RB1LD_1RA0RB_---0LG_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7758_05 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LG_0RE1LB_1RB1RD_0LA0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RG_0LE1RB_1LB1LD_0RA0RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7758_06 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LG_0RE1LB_1RB1RD_1LB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RG_0LE1RB_1LB1LD_1RB0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_0LE0RA_0RB---_0RA1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_0RE0LA_0LB---_0LA1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_08 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_0LE0RA_0RB---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_0RE0LA_0LB---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_09 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_0LE0RA_1RF---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_0RE0LA_1LF---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_10 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RA_0LF---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LA_0RF---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_11 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RA_1RB---_0RA1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LA_1LB---_0LA1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_12 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RA_1RB---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LA_1LB---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_13 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RA_1RD---_0RA1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LA_1LD---_0LA1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7758_14 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RA_1RD---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LA_1LD---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.
