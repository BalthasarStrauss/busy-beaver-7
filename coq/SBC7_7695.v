(* SBC7_7695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_7695_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE1RA_1RF0RB_1RG1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_7695_01 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE1RA_1RF0RB_1RG1RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7695_02 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE1RD_1RF0LA_1LC0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7695_03 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE1RD_1RF0LA_1LE0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011000 d1=011010 d1a=01101 *)
Lemma sbc7_7695_04 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0RA_1LE0RB_1RC1RF_---0LB_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_7695_05 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0RA_1LE0RB_1RC1RF_---1LA_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_7695_06 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0RA_1LE0RB_1RC1RF_---1LA_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7695_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7695_08 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0RE_1RE1RG_0RF0LF_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7695_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD1LD_0RE0LF_1LF1RB_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD1RD_0LE0RF_1RF1LB_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7695_10 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD1RB_0RE0LF_1LF0RA_0LA---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD1LB_0LE0RF_1RF0LA_0RA---_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7695_11 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD1RB_0RE0LF_1LF0RC_0LA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD1LB_0LE0RF_1RF0LC_0RA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7695_12 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD---_0LE1RG_0RA1LF_0LC0RD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7695_13 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_0RF---_1RB0RA_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_0LF---_1LB0LA_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7695_14 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_0RF---_1RB0RC_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_0LF---_1LB0LC_0RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
