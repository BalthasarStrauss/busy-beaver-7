(* SBC7_6690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LA_0LF0LG_1RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RA_0RF0RG_1LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LA_0RD0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RA_0LD0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LA_1RB0LF_0LC1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RA_1LB0RF_0RC1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LF_0RD0LG_1RB---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RF_0LD0RG_1LB---_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6690_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA1LD_1LE0LF_0RD1LA_1LC---_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6690_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA1LD_1LE0LF_0RD1RB_1LC---_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6690_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA1LD_1LE0LF_0RD1RB_1LC---_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6690_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA1LD_1LE0LF_0RD1RB_1LC---_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_1LE---_1LF0LG_1LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_1RE---_1RF0RG_1RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_1LE---_1LF0LG_1LB1LB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_1RE---_1RF0RG_1RB1RB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6690_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB1LD_1RE1LB_0LD0LF_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB1RD_1LE1RB_0RD0RF_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6690_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_0LE1LD_1LF---_1RG0RB_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6690_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_0LE1LD_1RF---_1RA0RB_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6690_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1LE1LD_1RF---_0RB1RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6690_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
