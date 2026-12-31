(* SBC7_8390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8390_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RE1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8390_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RF_1LE1RE_1LF0LA_0RE1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_8390_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RG_1LE0RE_0LA0LF_1LE0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8390_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0RC1RC_0LF1RD_0LD1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8390_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0RC1RC_0LF1RD_0LD1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8390_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0RC1RC_0LF1RD_1LA1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8390_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0RC1RC_0LF1RD_1LA1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8390_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RE1RE_0RB0LF_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8390_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RE1RE_0RB0LF_1LA0LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8390_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_0LC1RC_1RF0LD_0RG0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LE_0RC1LC_1LF0RD_0LG0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8390_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_0RF1RC_1LA0LD_0LE0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8390_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_1RA1RE_1RG0LF_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8390_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_1RE0RA_1RG0LF_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8390_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_1RE1RE_1RG0LF_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8390_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_1RF1RE_1RG0LF_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
