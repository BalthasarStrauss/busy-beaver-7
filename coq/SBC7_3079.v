(* SBC7_3079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3079_00 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RB_1LD1LE_1LF1LG_1LA0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LB_1RD1RE_1RF1RG_1RA0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_01 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RE_1LC0RG_1LA1RF_0LC---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RE_1LC0RG_1LA1RF_1LA---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_03 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RE_1RE0RG_1LA0RF_0LD---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_04 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RE_1RE0RG_1LA1RF_0LC---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RE_1RE0RG_1LA1RF_1LA---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_06 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RF_0LE0RG_1LA1LE_1LA---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_07 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RF_1RE0RG_1LA1RF_1LA---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_08 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_1LE0RF_1LA1RE_0RB1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_09 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_1LE0RF_1LA1RE_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_10 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_1LE0RF_1LA1RE_0RB1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_11 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_1RE0RF_1LA1RE_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_1RE0RF_1LA1RE_0RB1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3079_13 : ~halts (TM_from_str "1RB0LE_0LB1LC_0RD---_1LE0RE_0LF1RG_1RC1LD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_0LD---_1RE0LE_0RF1LG_1LC1RD_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3079_14 : ~halts (TM_from_str "1RB0LE_0LB1LC_0RD---_1LE0RE_0LF1RG_1RC1LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1RC_0LD---_1RE0LE_0RF1LG_1LC1RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
