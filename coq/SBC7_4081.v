(* SBC7_4081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4081_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_1RC0RE_0RB0LF_1LA1RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4081_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_0RB0RE_1RF0RD_1LA1RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4081_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1LA0RE_0RB0LD_1LA1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4081_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_1LA0RE_0RB0LE_1LA1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4081_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RB1LD_1RE0RC_1RA0LA_1LA0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4081_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RB1LD_1RE0RC_1RA0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=010111 d1a=0101 *)
Lemma sbc7_4081_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD0LD_1LE0LB_1RA1LA_---1RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4081_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD0RC_0LE0RG_1RF---_1LA0LD_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4081_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_0LD0LE_1LA0RF_0RB1RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4081_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LD1RE_---1LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RD1LE_---1RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4081_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LE---_1LF---_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RE---_1RF---_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4081_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LE---_1LF0LA_1LA1LE_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RE---_1RF0RA_1RA1RE_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4081_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LE---_1LF0LA_1LA1LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RE---_1RF0RA_1RA1RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4081_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RD_0LD0LE_1LA0RF_0RB1RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4081_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE1RD_0RC0RB_0LA1LE_1LC0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
