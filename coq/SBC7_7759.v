(* SBC7_7759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7759_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RE_0LF---_0RA1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LE_0RF---_0LA1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7759_01 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RE_0LF---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LE_0RF---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7759_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RE_1RB---_0RA1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LE_1LB---_0LA1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7759_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD1LG_1LE0RE_1RB---_0RA1RB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD1RG_1RE0LE_1LB---_0LA1LB_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7759_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD1LC_---0LE_1LA0RF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7759_05 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD1LC_0RA0LE_1LA0RG_1RE---_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_7759_06 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD---_1LE0RA_0LB0LA_1LG1RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD---_1RE0LA_0RB0RA_1RG1LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7759_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE---_0RB1RB_1RG1RE_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7759_08 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LG_0LE0LC_1LA0RA_0LE1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RG_0RE0RC_1RA0LA_0RE1LF_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7759_09 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD1LG_0LE0LC_1LA0RA_0LE1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD1RG_0RE0RC_1RA0LA_0RE1LF_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7759_10 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LB_1RG1LE_1RB1LE_0RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7759_11 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LB_1RG1RE_1RB1LE_0RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7759_12 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LC_1LA0RE_---1RF_1RB0RG_0LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7759_13 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0RA_1RA0LE_0LC0LF_0RC1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7759_14 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0RB_1LA1LE_0LD1RA_0RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
