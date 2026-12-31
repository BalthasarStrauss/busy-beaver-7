(* SBC7_10698.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10698) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10698_00 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RA0LD_1RA0LG_1RF---_0RD0RB_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_01 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RF0LD_1LE---_1LF0LG_0LB0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1LF0RD_1RE---_1RF0RG_0RB0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10698_02 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RF0LD_1LE---_1LF0LG_0LB0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1LF0RD_1RE---_1RF0RG_0RB0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_05 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_07 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_1LD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_1RD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10698_08 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_1LD1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_1RD1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_09 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_1LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_1RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_10 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_1LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_1RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_11 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE0RA_1LA0LG_1LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE0LA_1RA0RG_1RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_12 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE1LE_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE1RE_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_13 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE1LE_1LA0LG_1LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE1RE_1RA0RG_1RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10698_14 : ~halts (TM_from_str "1RB1RB_1LC1RF_---0LD_1LE1RF_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_---0RD_1RE1LF_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
