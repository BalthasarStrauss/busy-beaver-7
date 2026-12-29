(* SBC7_3150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_00 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_01 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_0LA1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_0RA1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_02 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_0LD1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_0RD1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_03 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_0LG1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_0RG1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_04 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_0RE1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_0LE1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_05 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_0RF1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_0LF1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_06 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_1RE1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_1LE1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3150_07 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LF0RD_1RE---_0RB1LG_1RF1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RF0LD_1LE---_0LB1RG_1LF1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3150_08 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RB0RD_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3150_09 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD0RC_0RE0RB_1LF0RA_1LA1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3150_10 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD0RC_0RE0RB_1LF0RA_1LA1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3150_11 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD1RC_1LA0RF_0LG1LD_0RA0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3150_12 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD1RC_1LA0RF_1LA1LD_0RG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3150_13 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD1RC_1LA0RF_1LA1LD_0RG0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3150_14 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RD1RC_1LA0RF_1LG1LD_0RA0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
