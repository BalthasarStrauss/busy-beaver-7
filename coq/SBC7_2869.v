(* SBC7_2869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1LE_1LA1RG_---1RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1LE_1LA1RG_1RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2869_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RC_1LA0RC_0LG0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RD_1LA0RA_---0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RD_1LA0RA_---1RG_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RD_1LA0RA_---1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RD_1LA0RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2869_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1RD_1LA0RA_1LA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2869_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LF_0LD---_1LA0RG_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LF_0LD---_1LA1RG_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2869_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LF_0LD---_1LA1RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2869_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LF_1LF---_1LA0RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2869_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LF_1LF---_1LA1RG_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2869_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LF_1LF---_1LA1RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_2869_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1RE1LG_1LF---_0RD0RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
