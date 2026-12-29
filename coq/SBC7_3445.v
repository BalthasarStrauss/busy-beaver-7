(* SBC7_3445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3445_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD---_1RA1RG_1RA1LA_1RD1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3445_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD---_1RA1RG_1RF1LA_1RD1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0LF_0LA0RB_0RC0LB_0RG0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0LF_0LA0RB_0RC0LE_0RG0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0LF_0LA0RB_0RC1RD_0RG0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA0RB_0RF---_1LA0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA0LB_0LF---_1RA0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA0RB_1RC---_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA0LB_1LC---_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA0RB_1RC---_1RB0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA0LB_1LC---_1LB0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3445_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RG_1RD0RE_1LF1RB_0LB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3445_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA---_0RC0LF_0RG0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA---_0RC0LG_0RD0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3445_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA---_0RC0LG_1RD0RG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3445_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA---_0RC0RF_0LG0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3445_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA---_0RC1LD_---0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3445_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA---_0RC1LD_0RB0RG_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
