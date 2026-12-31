(* SBC7_10319.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10319) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10319_00 : ~halts (TM_from_str "1RB1LG_0RC1RD_0LD1RB_0RE0LF_1LF1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_0RD1LB_0LE0RF_1RF1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10319_01 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA---_0RE0LE_1RF0RB_0LA0LA_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10319_02 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LA_0RE0RB_1RF0LE_0LA---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10319_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LG_1RE---_1LF1RF_0RB0LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10319_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0LA1LE_---0LF_0LA1LD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0RA1RE_---0RF_0RA1RD_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10319_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0LA1LE_---0LF_0RF1LD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0RA1RE_---0RF_0LF1RD_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10319_06 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0LA1LE_---0LF_0RF1LD_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0RA1RE_---0RF_0LF1RD_1RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_10319_07 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0LA1LE_0LA0LF_---1LD_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0RA1RE_0RA0RF_---1RD_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10319_08 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0LA1LE_0LA0LF_---1LE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0RA1RE_0RA0RF_---1RE_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_10319_09 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0LA1LE_0RF0LF_---1LD_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0RA1RE_0LF0RF_---1RD_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_10319_10 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0RD1LE_0LA0LF_---1LD_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0LD1RE_0RA0RF_---1RD_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10319_11 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0RD1LE_0LA0LF_---1LE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0LD1RE_0RA0RF_---1RE_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_10319_12 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1RB_0RF1LE_0LA0LF_---1LE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1LB_0LF1RE_0RA0RF_---1RE_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10319_13 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RB_0RE0LF_0LB1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1LB_0LE0RF_0RB1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10319_14 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RB_0RE0LF_1LF1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1LB_0LE0RF_1RF1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
