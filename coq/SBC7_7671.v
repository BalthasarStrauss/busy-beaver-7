(* SBC7_7671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0RF_0LA0RD_---0LG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0LF_0RA0LD_---0RG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0RF_0LA0RE_---0LG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0LF_0RA0LE_---0RG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0RF_0LA1RB_---0LG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0LF_0RA1LB_---0RG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0RG_0LA1LA_0LD0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0LG_0RA1RA_0RD0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7671_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LE_0LA1RB_---0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RE_0RA1LB_---0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7671_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1LF_0LA1RB_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1RF_0RA1LB_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RE_0LF1RB_0RD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LE_0RF1LB_0LD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RE_0LF1RB_1RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LE_0RF1LB_1LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RF_0LA0RD_---0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LF_0RA0LD_---0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RF_0LA0RE_---0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LF_0RA0LE_---0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RF_0LA1LA_---0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LF_0RA1RA_---0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7671_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RF_0LA1RB_---0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LF_0RA1LB_---0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7671_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA1RF_0LA1RB_---1LG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA1LF_0RA1LB_---1RG_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7671_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0RD1LE_0LA0LF_0RA0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0LD1RE_0RA0RF_0LA0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7671_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD1LE_0LA0RE_1RB0LF_0LD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD1RE_0RA0LE_1LB0RF_0RD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
