(* SBC7_5218.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5218) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5218_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5218_01 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RC_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5218_02 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5218_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RC_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000110 d1=101110 d1a=101 *)
Lemma sbc7_5218_04 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1RD_0LE0LC_1LB1LD_0RA1RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000110 d1=101110 d1a=101 *)
Lemma sbc7_5218_05 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1RD_0LE0LE_1LB1LD_0RA1RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5218_06 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LD1LC_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RD1RC_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5218_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LE0LD_1LE---_1RB0LF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RE0RD_1RE---_1LB0RF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5218_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LE0LD_1LE---_1RB0LF_1LC1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RE0RD_1RE---_1LB0RF_1RC1LG_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5218_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LE1RD_0RC0LE_0LF1RB_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RE1LD_0LC0RE_0RF1LB_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5218_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LE1RD_0RC0LE_0LF1RF_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RE1LD_0LC0RE_0RF1LF_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5218_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LF1RD_0LE1RG_0RB1LD_0LC1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5218_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA0LD_0LE0LE_1LC0RB_1RG---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 8%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5218_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA0LD_0LE1RB_1LC0RB_1RG---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5218_14 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RA1LD_0LE---_0LB0LG_1RA0RD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1LA1RD_0RE---_0RB0RG_1LA0LD_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.
