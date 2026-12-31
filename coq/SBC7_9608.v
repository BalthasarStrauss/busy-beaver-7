(* SBC7_9608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9608_00 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LD_1LA1RF_0LD0LD_0RG0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9608_01 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LD_1LA1RF_0LD0RA_0RG0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9608_02 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LD_1LA1RF_1RA0LD_0RG0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9608_03 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LD_1LA1RF_1RG0LD_0RE0RB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9608_04 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LG_1LA1RF_0LD0LD_0RE0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9608_05 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LG_1LA1RF_0LD0LD_0RE0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9608_06 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1LG_1LA1RF_1RA0LD_0RE0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9608_07 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RC_1LA0RC_1LG1LF_---0LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1LC_1RA0LC_1RG1RF_---0RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9608_08 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RF_1LA0RE_1LA0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9608_09 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RF_1LA1RE_1LA0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=011 d1a=01 *)
Lemma sbc7_9608_10 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RG_1LA0RE_1LF0LD_0RF1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_9608_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RG_1LA0RE_1LF0LD_1RB1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101 d1=110 d1a=- *)
Lemma sbc7_9608_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RG_1LA0RF_0LD1LD_1RC0LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9608_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RG_1LA0RF_0RE0LD_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9608_14 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RG_1LA0RF_0RE0LD_0RB1LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
