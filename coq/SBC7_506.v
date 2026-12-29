(* SBC7_506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_00 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LB_1RB1RD_0LG0LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RB_1LB1LD_0RG0RA_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_01 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LB_1RB1RD_0LG0LE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RB_1LB1LD_0RG0RE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_02 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LE_0LG1LF_0RD0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RE_0RG1RF_0LD0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_03 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_0LA1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_0RA1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_04 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_0LF1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_0RF1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_05 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_0LG1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_0RG1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_06 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_0RB1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_0LB1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_07 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_0RD1LF_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_0LD1RF_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_08 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_0RE1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_0LE1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_09 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_1RB1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_1LB1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_10 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_1RB1LF_0LG0LA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_1LB1RF_0RG0RA_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_11 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_1RB1LF_0LG0LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_1LB1RF_0RG0RE_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_12 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_1RD1LF_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_1LD1RF_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_13 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1LF_1RE1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1RF_1LE1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_506_14 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE1RA_0LA1LF_0LG0LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE1LA_0RA1RF_0RG0RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
