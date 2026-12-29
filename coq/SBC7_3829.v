(* SBC7_3829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3829_00 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RD0RB_1RE0LG_1LA1RB_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0LD0LB_1LE0RG_1RA1LB_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3829_01 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RE0RD_1RE0LG_1LA1RB_1LD---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0LE0LD_1LE0RG_1RA1LB_1RD---_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3829_02 : ~halts (TM_from_str "1RB0LF_0LC1LD_0RG0RD_1RE0LG_1LA1RB_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0LG0LD_1LE0RG_1RA1LB_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3829_03 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA0LC_1RE0RB_---0RF_1LC1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1RA0RC_1LE0LB_---0LF_1RC1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100110 d1=000110 d1a=- *)
Lemma sbc7_3829_04 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA1RD_0RE0LD_1RC0RG_1LB---_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1;1;0] [0;0;0;1;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3829_05 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LF0RD_1RE0LC_0RB0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1RF0LD_1LE0RC_0LB0LG_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_3829_06 : ~halts (TM_from_str "1RB0LF_0LC1LE_0LD1LB_1RA1LD_1RF0RE_1RG1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_0RD1RB_1LA1RD_1LF0LE_1LG1LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3829_07 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LA0RG_0LB0LA_1LE---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_1RA0LG_0RB0RA_1RE---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3829_08 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LA0RG_0LB0LA_1LE---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_1RA0LG_0RB0RA_1RE---_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3829_09 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LA0RG_0LB0LA_1RE---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_1RA0LG_0RB0RA_1LE---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3829_10 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LA0RG_0LB0LA_1RE---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_1RA0LG_0RB0RA_1LE---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3829_11 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LE1RA_0LA0RG_0RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_3829_12 : ~halts (TM_from_str "1RB0LF_0LC1LE_1LD1LC_1LA1LB_1RC0RF_1LG1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_1RD1RC_1RA1RB_1LC0LF_1RG1LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3829_13 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RE1LD_1LA0RB_0RD0LC_1RF0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_1LE1RD_1RA0LB_0LD0RC_1LF0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3829_14 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RG0RD_1LA---_0RE0RA_1LB1RC_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
