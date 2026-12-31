(* SBC7_9989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9989_00 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_1RA1RA_1RB0LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_1LA1LA_1LB0RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9989_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_1RA1RA_1RB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_1LA1LA_1LB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9989_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_1RA1RF_1RB0LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_1LA1LF_1LB0RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9989_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_1RF0LG_1RB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_1LF0RG_1LB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9989_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_1RF0LG_1RB1LE_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_1LF0RG_1LB1RE_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9989_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_1RF1RA_1RB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_1LF1LA_1LB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9989_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RD0RB_1RE1RG_1LA0RF_0LE1LF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9989_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_0LA0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_0RA0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9989_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9989_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_1LC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_1RC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9989_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_1RA0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_1LA0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9989_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_1RE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_1LE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9989_12 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RG0LD_1LE1RG_1RA0LD_---1RG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9989_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD0LB_1RE0RA_0LC0RD_1LG---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1RD0RB_1LE0LA_0RC0LD_1RG---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_9989_14 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LE0RD_0RB1LA_1LA0LE_1LG---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1RE0LD_0LB1RA_1RA0RE_1RG---_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.
