(* SBC7_10684.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10684) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10684_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RE1RG_1RA1LE_1RE1RB_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10684_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_1LE---_0RF0LB_1RG1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_1RE---_0LF0RB_1LG1RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10684_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_1LE---_0RF0LB_1RG1LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_1RE---_0LF0RB_1LG1RF_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=00 d1a=1 *)
Lemma sbc7_10684_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LB0LD_1RE0LC_1RF---_0RG0RE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [0;0] [1;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_10684_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_0LC1LD_1RE1RB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_10684_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_0LC1LD_1RE1RB_0RA1RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10684_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RA0LD_0LE1RC_1RF0LA_0RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10684_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RA0LD_0LE1RC_1RF0LA_0RG---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10684_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RE1LD_0LB1LG_---0LF_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LE1RD_0RB1RG_---0RF_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10684_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LC_1LE0LG_1LF1LB_1RE1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0RC_1RE0RG_1RF1RB_1LE1LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10684_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10684_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10684_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10684_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_10684_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_0LB0LC_0RA0LC_1RA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_0RB0RC_0LA0RC_1LA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
