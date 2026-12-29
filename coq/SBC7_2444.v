(* SBC7_2444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_2444_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0RG_1LF0LB_0LA---_1RF1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2444_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LA_0RB1LB_1RD1RF_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_2444_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LB1LE_1RF0RA_0RG1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_2444_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LB1LE_1RF0RA_0RG1RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_2444_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LB1LE_1RF0RA_1RG1RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_2444_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LB1LE_1RF0RA_1RG1RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2444_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LF1LE_1RG0RA_1LB0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2444_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LF1LE_1RG0RA_1LB0RC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2444_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LF1LE_1RG0RA_1LB1LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_2444_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LF1LE_1RG0RA_1LB1RC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2444_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LB_1LF1LE_1RG0RA_1LB1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2444_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LE_1LA1LD_0LG0LF_---0RA_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RE_1RA1RD_0RG0RF_---0LA_0LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_2444_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LE_1LA1LD_1LG0LF_---0RA_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RE_1RA1RD_1RG0RF_---0LA_0LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2444_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LE_1LA1LD_1LG0LF_---0RA_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RE_1RA1RD_1RG0RF_---0LA_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2444_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LE_1LA1LD_1LG0LF_---0RA_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RE_1RA1RD_1RG0RF_---0LA_0LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
