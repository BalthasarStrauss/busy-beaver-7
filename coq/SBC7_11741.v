(* SBC7_11741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_01 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_02 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11741_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE0LD_0RE1RG_0LB0RF_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_11741_07 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RF0LD_1RA0RE_0LF---_1LG0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_11741_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LA1LG_1RF1RA_0LE0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_11741_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LA1LG_1RF1RA_1RB0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=1 *)
Lemma sbc7_11741_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LA1LG_1RF1RA_1RB0RF_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11741_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LE0LG_1RF1RA_0LE0RF_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11741_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_---0LD_1LE0LG_1RF1RA_0LE0RF_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_11741_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD0RC_1LA1LG_1RF---_0LD1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11741_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LE0LD_1LA---_1RF0LG_0RB0RF_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
