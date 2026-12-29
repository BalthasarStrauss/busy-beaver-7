(* SBC7_7749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_1LF1RD_0RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_1RF1LD_0LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_1LF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_1RF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1RF_1RD0LF_1LB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1LF_1LD0RF_1RB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1RF_1RD0LF_1RB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1LF_1LD0RF_1LB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1RF_1RD1LF_1LB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1LF_1LD1RF_1RB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1RF_1RD1LF_1RB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1LF_1LD1RF_1LB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE1LG_0LC0RF_1LA1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE1RG_0RC0LF_1RA1LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0RE_1LE0RF_1RD1LG_1LA1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0LE_1RE0LF_1LD1RG_1RA1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0RE_1LE1RF_1RD1LG_1LB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0LE_1RE1LF_1LD1RG_1RB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0RE_1LE1RF_1RD1LG_1RB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0LE_1RE1LF_1LD1RG_1LB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_10 : ~halts (TM_from_str "1RB1LC_1LA1RC_0RD0LG_1LE1RD_1LB1LF_1LE0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_0LD0RG_1RE1LD_1RB1RF_1RE0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_7749_11 : ~halts (TM_from_str "1RB1LC_1LA1RC_0RD1LD_1RE0LB_1RF1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_12 : ~halts (TM_from_str "1RB1LC_1LA1RC_1LD0LG_1LE1RD_1RD1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_1RD0RG_1RE1LD_1LD1RF_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7749_13 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LG_1LE1RD_1RD1LF_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LC_1LD0RG_1RE1LD_1LD1RF_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_7749_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LF_1LE1RB_1LG0RF_---0RD_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB0RF_1RE1LB_1RG0LF_---0LD_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
