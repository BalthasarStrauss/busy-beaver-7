(* SBC7_513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_513_00 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RF_0RF1LC_0LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LF_0LF1RC_0RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_513_01 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RF_1LB1LC_0LA0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LF_1RB1RC_0RA0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_513_02 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RG_0RA1LF_0LG0LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LG_0LA1RF_0RG0RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_513_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RG_1LB1LC_0LA0RC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LG_1RB1RC_0RA0LC_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_513_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RG_1LB1LC_0LA0RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LG_1RB1RC_0RA0LF_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_513_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RG_1LB1LC_1LA0RC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LG_1RB1RC_1RA0LC_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_513_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RG_1LB1LC_1LA0RC_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LG_1RB1RC_1RA0LC_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_513_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RG_1LF1LC_1LA0RC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LG_1RF1RC_1RA0LC_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_513_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RC_1RE0RG_0RA0LB_1RC0LG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_513_09 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE0RA_0LF0RD_1RA1LG_0LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11011 *)
Lemma sbc7_513_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE1RE_0LF0LF_1RA0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11011 *)
Lemma sbc7_513_11 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE1RE_1RD0LF_1RA0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_513_12 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RG_0LE0RA_0LG0RF_0LE0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_513_13 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RG_1RE1LF_1LB1RE_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LG_1LE1RF_1RB1LE_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_513_14 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LB_0LE1RB_1LB1RE_0LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RB_0RE1LB_1RB1LE_0RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.
