(* SBC7_7744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_1LE0RF_1RD0LG_0RB0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_1RE0LF_1LD0RG_0LB0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7744_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE0RE_1RF---_1RC1LB_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RG_0RE0LE_1LF---_1LC1RB_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7744_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE0RE_1RF---_1RC1RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RG_0RE0LE_1LF---_1LC1LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7744_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LG_0LE0RE_1RF---_1RC1RB_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RG_0RE0LE_1LF---_1LC1LB_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0LE_0RF---_0RG0LG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0RE_0LF---_0LG0RG_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RG_0RF---_0RG0LG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LG_0LF---_0LG0RG_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RG_1LF1RF_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LG_1RF1LF_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RG_1RF0LF_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LG_1LF0RF_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0RG_1RF0LF_1LG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0LG_1LF0RF_1RG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE1LE_1LF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE1RE_1RF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0LE_1LF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0RE_1RF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RE_1LF1RD_1LG---_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LE_1RF1LD_1RG---_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_0RD---_1LA1RG_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_0LD---_1RA1LG_0LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD---_1LA0RG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD---_1RA0LG_0RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7744_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD---_1LA0RG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD---_1RA0LG_0RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
