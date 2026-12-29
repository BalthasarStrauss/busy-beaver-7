(* SBC7_2168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LE_1RC0LG_1RC1LA_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RE_1LC0RG_1LC1RA_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_0LE0LG_1LB---_1RB1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_0RE0RG_1RB---_1LB1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_0LE0LG_1LB---_1RB1RA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_0RE0RG_1RB---_1LB1LA_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_0LE0LG_1LB---_1RB1RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_0RE0RG_1RB---_1LB1LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_1LE0LG_0LB---_1RB0RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_1RE0RG_0RB---_1LB0LE_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_1LE0LG_0LB---_1RB1LA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_1RE0RG_0RB---_1LB1RA_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_1LE0LG_0LB---_1RB1LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_1RE0RG_0RB---_1LB1RF_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LF_1LE0LG_1LB1RC_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RF_1RE0RG_1RB1LC_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2168_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2168_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LG_0RE0LE_0LA1LB_1RB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RG_0LE0RE_0RA1RB_1LB0LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
