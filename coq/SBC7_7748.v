(* SBC7_7748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF0LA_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF0RA_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF0LF_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF0RF_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF0RA_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF0LA_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF0RA_1RE---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF0LA_1LE---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF0RB_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF0LB_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1LA_0RG---_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1RA_0LG---_0RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1LA_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1RA_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1LD_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1RD_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1LD_1RE---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1RD_1LE---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1LF_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1RF_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1RA_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1LA_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1RC_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1LC_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1RD_0RE---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1LD_0LE---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1RD_0RE---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1LD_0LE---_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7748_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1RD_0RE---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1LD_0LE---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
