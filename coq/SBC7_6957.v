(* SBC7_6957.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6957) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_00 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_01 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_02 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_03 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_04 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_05 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF1RF_1LA1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF1LF_1RA1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6957_06 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LG0RF_0LD0LC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RG0LF_0RD0RC_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6957_07 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LG0RF_0LD0LF_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RG0LF_0RD0RF_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6957_08 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD1RE_0LC1LA_1RF---_0RB0RG_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6957_09 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD1RE_0LC1RA_1RF---_0RB0RG_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6957_10 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD1RG_1LE1LA_0RB0RF_0RE1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6957_11 : ~halts (TM_from_str "1RB1LA_0RC0LD_0LD0RE_1RE1LC_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6957_12 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_6957_13 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA---_1RC1RE_0LF1LG_0LA1LE_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RD_1RA---_1LC1LE_0RF1RG_0RA1RE_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6957_14 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA1RG_0RC0RE_1LF---_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
