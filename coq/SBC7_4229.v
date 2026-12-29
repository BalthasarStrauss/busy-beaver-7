(* SBC7_4229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4229_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD1LE_0LG0LC_0LA0RF_0LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD1RE_0RG0RC_0RA0LF_0RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4229_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0LD_0RE1RF_1LF1RA_0LC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_4229_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RG_1LB0RB_1RA1RA_0LE1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4229_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RG_1LB0RB_1RB1RA_0LE1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4229_04 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1LG_0RE---_1LF0RF_0LC0RD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1RG_0LE---_1RF0LF_0RC0LD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4229_05 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1LG_0RE---_1LF0RF_0LC1LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1RG_0LE---_1RF0LF_0RC1RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_4229_06 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_1LB0RB_1RA1RA_0LE1LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4229_07 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4229_08 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD---_1LE0RE_0LB1LC_1LG0LE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD---_1RE0LE_0RB1RC_1RG0RE_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4229_09 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1LE0RB_0LA1RC_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4229_10 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1LE0RB_0LA1RC_1LE0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4229_11 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1LE0RB_0LA1RF_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4229_12 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_0RB0RE_1LA0LF_1LE0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4229_13 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_1RB1LE_0LG0LC_0LC1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD---_1LB1RE_0RG0RC_0RC1LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4229_14 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_1RB1LE_0LG0RB_0LC1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD---_1LB1RE_0RG0LB_0RC1LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
