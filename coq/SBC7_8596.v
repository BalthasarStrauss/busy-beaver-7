(* SBC7_8596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8596_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA1RF_1LF0LG_0LA0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA1LF_1RF0RG_0RA0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RD_1LF0RA_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LD_1RF0LA_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RD_1RA1LF_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LD_1LA1RF_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF---_1LC0LD_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF---_1RC0RD_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0LA0LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0RA0RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0LA0LD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0RA0RD_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0LA0LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0RA0RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0LA0LF_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0RA0RF_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0LA0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0RA0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0LA0LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0RA0RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF0LB_0RE0LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF0RB_0LE0RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF1LD_0LA0LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF1RD_0RA0RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF1LD_0LA0LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF1RD_0RA0RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_8596_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF1LD_0RE0LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF1RD_0LE0RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8596_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0RE0LG_1LF1LB_0LA0LF_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0LE0RG_1RF1RB_0RA0RF_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
