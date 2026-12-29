(* SBC7_7745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_0LC1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_0RC1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_0LC1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_0RC1LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_0LG1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_0RG1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_0RE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_0LE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7745_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_12 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_13 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7745_14 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RF_1RD0LG_1LA1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LF_1LD0RG_1RA1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
