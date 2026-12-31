(* SBC7_9600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0LD_0RG---_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0LF_0RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0LF0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9600_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LF0RA_1LA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_1RA0LD_0RG---_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9600_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RG_0LF0RA_1LA0LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_9600_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LE---_0LF0RE_1LG0LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LE_1RE---_0RF0LE_1RG0RG_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LE0LG_0LF0RA_1LA0RC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9600_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_0LD1LA_1RA0LC_0RE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9600_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_0LD1LA_1RA0LC_0RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9600_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1LA0LD_0LD0RA_---0RG_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
