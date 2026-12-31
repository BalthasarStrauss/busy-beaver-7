(* SBC7_17146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_00 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LC1LD_1LE0LC_1RA0RB_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_01 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LC1LD_1LE0LC_1RA0RB_0RE0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_02 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LE1LD_1LE0LF_1RA0RC_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_03 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LE1LD_1LE0RB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_04 : ~halts (TM_from_str "1RB1RF_0LC1LG_0LE1LD_1LE1RB_1RA0RC_0RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17146_05 : ~halts (TM_from_str "1RB1RF_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17146_06 : ~halts (TM_from_str "1RB1RF_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_07 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LA1LD_1LE1RB_1RA0RC_0RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17146_08 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LF0RD_0LE---_1LB0RC_1RG0RE_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17146_09 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LG1LD_1LE0RB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17146_10 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RE1LD_1LE---_0RA1LG_0RA0LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LE1RD_1RE---_0LA1RG_0LA0RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17146_11 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE---_0RA1LG_0RA0LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE---_0LA1RG_0LA0RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17146_12 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE0LF_0RD1LB_1LC0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE0RF_0LD1RB_1RC0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17146_13 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE0RA_0LC1LB_0RA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE0LA_0RC1RB_0LA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17146_14 : ~halts (TM_from_str "1RB1RF_0LC1LG_1RF1LD_1LE0RA_0RE1LB_0RA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RG_1LF1RD_1RE0LA_0LE1RB_0LA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
