(* SBC7_8217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_8217_00 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1LC_1LE0RG_1LF0LF_0LA1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1RC_1RE0LG_1RF0RF_0RA1RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_8217_01 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RA_1LE0RG_1LF0LF_0LA1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LA_1RE0LG_1RF0RF_0RA1RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_8217_02 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RA_1LE1RF_1LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LA_1RE1LF_1RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8217_03 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1LE0RG_0LF---_0LA0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1RE0LG_0RF---_0RA0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8217_04 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1LE0RG_0LF---_0LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1RE0LG_0RF---_0RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_8217_05 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RF_1LE1RF_1LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LF_1RE1LF_1RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8217_06 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD---_0LE1RF_1LA0RD_0RD1RG_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8217_07 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RE_0LA0RG_1LA---_1RA0LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8217_08 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1LE_0LA0RE_0RB0LC_1RG---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8217_09 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1LE_0LA0RG_0RB---_0RD1RC_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8217_10 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1LE_0LA0RG_0RB---_0RD1RG_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8217_11 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RB_1LE0RC_0LA1LF_0LA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LB_1RE0LC_0RA1RF_0RA1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8217_12 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RB_1LE0RC_0RE1LF_0LA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LB_1RE0LC_0LE1RF_0RA1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8217_13 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0LD_0RF1RG_1RC0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8217_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RE_0LA0RB_0RD0LA_0LF0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
