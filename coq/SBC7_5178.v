(* SBC7_5178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_00 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1LE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1RE_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5178_01 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1LG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1RG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_02 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_03 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_04 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RG_0RB---_1LF0RB_0LA1LB_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_05 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RG_0RB---_1LF1LD_0LA1RG_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_06 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RG_0RB0RD_1LF0RB_0LA1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5178_07 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RG_0RB0RD_1LF1LD_0LA1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5178_08 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD---_1LE0RG_1RA1LF_0LD0LB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD---_1RE0LG_1LA1RF_0RD0RB_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5178_09 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD---_1LE0RG_1RA1LF_0LD0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD---_1RE0LG_1LA1RF_0RD0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5178_10 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD---_1LE0RG_1RA1LF_0LD1RD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD---_1RE0LG_1LA1RF_0RD1LD_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5178_11 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD---_1LE1RF_1RA1LF_0LG0RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD---_1RE1LF_1LA1RF_0RG0LF_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5178_12 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LE_1LB1RG_1LF1LB_1RF1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5178_13 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LE_1LC1RG_1LF1LB_1RF1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5178_14 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LB0RA_1LC0LE_1LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RB0LA_1RC0RE_1RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
