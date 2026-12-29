(* SBC7_3407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RB_0RC1RD_0RD0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RB_0RC1RD_0RD1LB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3407_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RB_0RC1RE_0RD0LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3407_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RB_0RC1RE_0RD0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA1LF_0RC1LD_1RE1RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA1RA_0RC0LB_1RE0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3407_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA1RA_0RC0LB_1RE0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA1RB_0RC0LD_1LD---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA1RB_0RF0LD_1LD---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3407_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA1RE_0RC0LB_1LF1RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_3407_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RG_0LA---_1LF0RA_1LA0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LG_0RA---_1RF0LA_1RA0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3407_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RG_0LA---_1LF0RA_1LA0LD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LG_0RA---_1RF0LA_1RA0RD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_3407_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RG_0LA---_1LF0RA_1LA0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LG_0RA---_1RF0LA_1RA0RD_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3407_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RG_0LA0LD_1LF1LC_0LB---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LG_0RA0RD_1RF1RC_0RB---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3407_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RG_0LA0LD_1LF1LC_1LD---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LG_0RA0RD_1RF1RC_1RD---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
