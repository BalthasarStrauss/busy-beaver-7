(* SBC7_4820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4820_00 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LE0RD_1RA1LC_1LD1RF_0RG---_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4820_01 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LF0RD_1RA1LE_0LF0LG_1LD1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_4820_02 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1LG_1LC0RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_4820_03 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4820_04 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RE0RD_1RA1LE_0LF0LG_0RB1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4820_05 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RE0RD_1RA1LE_0LF0LG_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4820_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RE0RD_1RA1LE_0LF0LG_1LD1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4820_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RE0RD_1RA1LE_0LF0LG_1LD1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4820_08 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LC_0LF---_1LG0RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4820_09 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LD0LB_0LE0LF_0RA0RA_1LG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LC_1RD0RB_0RE0RF_0LA0LA_1RG1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4820_10 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LD0LB_0LE0LF_0RA0RD_1LG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LC_1RD0RB_0RE0RF_0LA0LD_1RG1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4820_11 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LD0LB_0LE0LF_0RA1LE_1LG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LC_1RD0RB_0RE0RF_0LA1RE_1RG1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=011111 d1a=01 *)
Lemma sbc7_4820_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RE0LD_1LB1LF_0RA0RA_---0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [0;1;1;1;1;1] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_4820_13 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RF0LD_1LE0LA_1RB0LE_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4820_14 : ~halts (TM_from_str "1RB0RA_1LC1RD_---0LD_0RE1LE_0LF1RG_1RA1LC_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
