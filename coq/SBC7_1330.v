(* SBC7_1330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_1RD1LE_0RF0LA_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_1RD1LE_0RF0LA_1RA0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_1RD1LE_0RF0LA_1RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_1RE0LA_0RF1LD_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_1RE0LA_0RF1LD_1RA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1330_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RB_0RE1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_07 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RB_0RE1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1330_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RB_0RE1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1330_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RG_0RE1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1330_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_0RD1LE_0LA0RG_0RE1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_1330_11 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_1LE---_0LA0RA_0RA0LB_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LF_1RE---_0RA0LA_0LA0RB_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_1330_12 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_1LE---_0LA0RA_0RA0LE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LF_1RE---_0RA0LA_0LA0RE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_1330_13 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_1LE---_0LA0RA_0RA0LE_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LF_1RE---_0RA0LA_0LA0RE_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_1330_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RF_1LE---_0LA1LE_0RA0LB_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LF_1RE---_0RA1RE_0LA0RB_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
