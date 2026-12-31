(* SBC7_12527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_0LG0RA_0RE1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1LC0RA_0RE1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1LC0RA_0RE1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1LG0RA_0RE1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1RA0RA_0RE1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1RA0RA_0RE1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1RB0RA_0RE0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1RB0RA_0RE1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1RB0RA_0RE1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RC_1RE0LC_1RB0RA_0RE1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12527_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RE_1RE0LC_1LD0RA_0RE0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12527_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LD---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12527_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LD_1LE0RA_1LC1LF_0RC0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12527_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LE_0LC0RA_1LC1RE_0RA0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12527_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LE_0LC0RA_1LC1RE_0RA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
