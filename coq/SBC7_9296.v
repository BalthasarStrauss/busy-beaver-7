(* SBC7_9296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9296_00 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RE_0RC0LD_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LE_0LC0RD_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9296_01 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RE_0RC0RE_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LE_0LC0LE_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9296_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RE_0RC1LB_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LE_0LC1RB_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9296_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RE_0RC1LD_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LE_0LC1RD_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9296_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RE_0RD0RE_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LE_0LD0LE_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_9296_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RE_1LA0LA_1LF0RG_1LB---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LE_1RA0RA_1RF0LG_1RB---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9296_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA---_0LF1RG_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA---_0RF1LG_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9296_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA---_0LF1RG_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA---_0RF1LG_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9296_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0LD_0LF---_1LC1RA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0RD_0RF---_1RC1LA_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9296_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0LD_0LF---_1LC1RC_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0RD_0RF---_1RC1LC_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9296_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0LF_1RB---_1LC0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0RF_1LB---_1RC0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9296_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0LF_1RB---_1LC0LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0RF_1LB---_1RC0RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9296_12 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0RC_0LF---_1LC0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0LC_0RF---_1RC0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9296_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0RD_0LF---_1LC0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0LD_0RF---_1RC0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9296_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RG_0LA0RD_0LF---_1LC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LG_0RA0LD_0RF---_1RC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
