(* SBC7_1596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1596_00 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0RD_0LA1RC_1LA1LD_1LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0LD_0RA1LC_1RA1RD_1RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1596_01 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0RD_1LD1RC_1LA1LD_1LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0LD_1RD1LC_1RA1RD_1RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1596_02 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0RD_1RC1RC_1LA0RD_1LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0LD_1LC1LC_1RA0LD_1RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1596_03 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RE0RD_1RC1RC_1LA1LD_1LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LE0LD_1LC1LC_1RA1RD_1RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1596_04 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1596_05 : ~halts (TM_from_str "1RB0LB_1LC0LG_0RE1LD_0LE1LD_1RE1RF_0RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1596_06 : ~halts (TM_from_str "1RB0LB_1LC0LG_0RE1RD_0LE1LD_1RE1RF_0RA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1596_07 : ~halts (TM_from_str "1RB0LB_1LC0RA_0RF1RD_0RC0RE_1LC0RG_0LA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_1596_08 : ~halts (TM_from_str "1RB0LB_1LC0RA_0RF1RD_0RC0RE_1LF0RG_0LA1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1596_09 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA0LD_1RE---_1RF1RC_0RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1596_10 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE---_0RF1RE_0RG0RD_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1596_11 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE---_0RF1RE_0RG0RD_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1596_12 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE---_0RF1RE_0RG0RD_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1596_13 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE---_0RF1RE_0RG0RD_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1596_14 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE---_0RF1RE_1LC0RG_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
