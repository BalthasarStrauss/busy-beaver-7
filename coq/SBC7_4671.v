(* SBC7_4671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4671_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE0RA_1RD1LF_0LB0LG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4671_01 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE1RG_1RA1LF_1RE0LD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4671_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1RC1LE_1RA1LF_1RE0LB_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4671_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD1LF_1LE---_1LF0LB_0LA0LC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_0RD1RF_1RE---_1RF0RB_0RA0RC_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4671_04 : ~halts (TM_from_str "1RB0RA_0RC1RG_0RD---_1LD0LE_1LF1RC_1RA1LG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4671_05 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LB1RD_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4671_06 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD---_1RE0LF_1RA1LD_1LE1RG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4671_07 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LB_1LE0RE_1RF0LC_0RA0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4671_08 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LF_0LE0LD_1RB1LC_0RA---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RF_0RE0RD_1LB1RC_0LA---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4671_09 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LF_0LE0LD_1RB1LC_0RE---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RF_0RE0RD_1LB1RC_0LE---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4671_10 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RA_0LE1LG_0RA0LF_1LG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LA_0RE1RG_0LA0RF_1RG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4671_11 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RA_0LE1LG_0RA0LF_1RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LA_0RE1RG_0LA0RF_1LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4671_12 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RA_0LE1LG_1LB0LF_1LG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LA_0RE1RG_1RB0RF_1RG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4671_13 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RA_0LE1LG_1LB0LF_1RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LA_0RE1RG_1RB0RF_1LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4671_14 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RA_0LE1LG_1LF0LF_1RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LA_0RE1RG_1RF0RF_1LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
