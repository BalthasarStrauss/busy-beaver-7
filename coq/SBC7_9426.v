(* SBC7_9426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_00 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA0RA_0LF---_1LG0LD_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0LA_0RF---_1RG0RD_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_01 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA0RA_0LF---_1LG0LD_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0LA_0RF---_1RG0RD_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_02 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA0RA_0LF---_1RG0LD_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0LA_0RF---_1LG0RD_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA0RG_0LF---_1LC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA0LG_0RF---_1RC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1LB_1LF0LG_1LC1RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1RB_1RF0RG_1RC1LD_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1LG_0LF---_1LC0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1RG_0RF---_1RC0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9426_06 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1RB_0LF0LG_1LC1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1LB_0RF0RG_1RC1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9426_07 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1RB_0LF0LG_1RE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1LB_0RF0RG_1LE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_08 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1RB_1LD1LF_0RC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1LB_1RD1RF_0LC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_09 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1RG_0LF---_1LC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1LG_0RF---_1RC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9426_10 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RD_0LA1RG_0LF0RA_1LC0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LD_0RA1LG_0RF0LA_1RC0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_9426_11 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RE_0RA0LF_0LD---_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LE_0LA0RF_0RD---_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_9426_12 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RE_1LE1LB_1RF0LC_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9426_13 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RF_0LA0LD_1RA1LC_0LE0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LF_0RA0RD_1LA1RC_0RE0LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9426_14 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RF_0LA0LD_1RA1LC_0LE1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LF_0RA0RD_1LA1RC_0RE1LG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.
