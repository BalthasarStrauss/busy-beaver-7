(* SBC7_3749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3749_00 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LA0RC_1LD0LF_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RA0LC_1RD0RF_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3749_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LA0RC_1LD0LF_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RA0LC_1RD0RF_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3749_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LA1LD_1LD0LF_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RA1RD_1RD0RF_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3749_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LA1LD_1LD0LF_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RA1RD_1RD0RF_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3749_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LG0RA_1LF0LD_1LA0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RG0LA_1RF0RD_1RA0LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3749_05 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LG0RA_1LF0LD_1LA0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RG0LA_1RF0RD_1RA0LC_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3749_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LG0RA_1LF0LD_1LA1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RG0LA_1RF0RD_1RA1RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3749_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC0LG_0LA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC0RG_0RA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3749_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC0RF_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC0LF_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3749_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC1LA_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC1RA_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3749_10 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC1LB_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC1RB_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3749_11 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LG0LB_0LC1RB_0LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RG0RB_0RC1LB_0RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3749_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3749_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RG_1RA1LD_0RB0RF_1LG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3749_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RG_1RF1LE_0LC0RD_0RA0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
