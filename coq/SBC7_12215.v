(* SBC7_12215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12215_00 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RE1LD_0LB1LG_0RF0RE_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12215_01 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1RD_1RE0LG_1RF0RA_1RG---_1LD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12215_02 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12215_03 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_12215_04 : ~halts (TM_from_str "1RB1RG_0LC0RC_1LD0LB_1LE---_1RF0LB_1RB1RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12215_05 : ~halts (TM_from_str "1RB1RG_0LC0RC_1LF1LD_0LE0RG_1LA0LB_1RD---_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1RF1RD_0RE0LG_1RA0RB_1LD---_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_12215_06 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_0LE0RF_1LF0RE_1LB0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_0RE0LF_1RF0LE_1RB0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12215_07 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB0RE_0RF0LB_0RA---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12215_08 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB0RE_0RF0LB_0RA---_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12215_09 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB0RG_0RF0LB_0RA---_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12215_10 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB0RG_0RF0LB_0RA---_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12215_11 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB0RG_0RF1LA_0RA---_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_12215_12 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB1LA_0RF0LB_0RA---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12215_13 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB1RG_0RF0LB_0RA---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_12215_14 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_0LB1RG_0RF0LB_0RA---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
