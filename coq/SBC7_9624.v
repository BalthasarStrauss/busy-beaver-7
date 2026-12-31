(* SBC7_9624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_9624_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0LE_0LC0RF_1LB1LC_0RA---_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9624_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9624_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RB_1LA1RF_1RA0LD_0RE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9624_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RD_1LA0LE_0RF1RC_0LD0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9624_04 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RF_0LA1RB_0LB0LA_0RD1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9624_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RF_0LA1RB_0LB0LA_0RD1RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9624_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RF_1LA1LC_1RF1RC_1LA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9624_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LD_1LA1RF_0LD0LD_0RE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9624_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LD_1LA1RF_1RA0LD_0RE0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9624_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LF_1LA1RD_1LB0LA_---1LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RF_1RA1LD_1RB0RA_---1RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9624_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LF_1LA1RD_1LB0LA_---1LA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RF_1RA1LD_1RB0RA_---1RA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_9624_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RB_0RE1LA_1LF0RB_1LA0RC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_9624_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RB_1LE0RA_1LC0LF_0LE1LB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9624_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RC_1LA---_1LG1LF_0RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LC_1RA---_1RG1RF_0LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9624_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RC_1LA---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LC_1RA---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
