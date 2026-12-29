(* SBC7_3272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_00 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1LD_0LB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_01 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1LF_1LD---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_02 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1LF_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_03 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RC_0LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_04 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RC_0LB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_05 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RC_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_06 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RC_1LD---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_07 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RD_0LB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_08 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RD_1LD---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_09 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LA0RB_0RF1RF_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3272_10 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RG_0LE0RB_0RF1LD_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_11 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LA_1LA0RC_0LF1LG_0RA0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RA_1RA0LC_0RF1RG_0LA0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3272_12 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LA_1LA0RC_1LF---_1LD0LG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RA_1RA0LC_1RF---_1RD0RG_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3272_13 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LG_1LA0LF_1LD0RF_0LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RG_1RA0RF_1RD0LF_0RA0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3272_14 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LG_1LA0LF_1LD1RB_0LA0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RG_1RA0RF_1RD1LB_0RA0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
