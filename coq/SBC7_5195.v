(* SBC7_5195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5195_00 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0LF_0LE0LD_1RB1LC_0RE---_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0RF_0RE0RD_1LB1RC_0LE---_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_01 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF0RC_0LA0LA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_02 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF0RC_0LA0LD_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_03 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF0RC_0LA0LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_04 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF1RE_0LA0LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_05 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF1RF_0LA0LA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_06 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF1RF_0LA0LD_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_07 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE0RC_1LF1RF_0LA0LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5195_08 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE1LG_0RA0LF_1LG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0LA_0RE1RG_0LA0RF_1RG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5195_09 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE1LG_1LB0LF_1LG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0LA_0RE1RG_1RB0RF_1RG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5195_10 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_0LE1LG_1LB0LF_1RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0LA_0RE1RG_1RB0RF_1LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5195_11 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RA_1RE0RC_0LE1LF_0LA0LD_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_5195_12 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0RE_0LE1RA_1RF0LF_0LB0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=00 d1a=1 *)
Lemma sbc7_5195_13 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD0LE_0LC---_1LF0RG_1LE1LA_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [0;0] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_5195_14 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD1RC_1LE0RE_0RA0LF_1LD1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
