(* SBC7_6944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6944_00 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_1LE1LF_1LF1LF_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_1RE1RF_1RF1RF_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6944_01 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_1LE1LF_1LF1LF_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_1RE1RF_1RF1RF_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_02 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_0RF0RD_0LG1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_03 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_0RF0RD_0LG1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_04 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_1LF0RD_0LE1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_05 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_1LF0RD_0LE1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_06 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_1LF0RD_0LE1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_07 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_1LF0RD_0LE1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_08 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_1LF0RD_0LG1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_09 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RB_0RE0RG_1LF0RD_0LG1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_10 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RB_0RE0RG_1LF0RD_0LE1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6944_11 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RB_0RE0RG_1LF0RD_0LE1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6944_12 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RG_1RE0LF_0LD---_1RG1LD_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6944_13 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RG_1RE0LF_1LD---_1RG1LD_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6944_14 : ~halts (TM_from_str "1RB1LA_0LC0LB_0LG1RD_0RE---_0RF1RA_1LB0RC_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RB_0RG1LD_0LE---_0LF1LA_1RB0LC_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
