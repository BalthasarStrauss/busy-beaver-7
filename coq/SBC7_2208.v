(* SBC7_2208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RF0RF_1LG0RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RF0RF_1LG0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RF0RF_1LG0RD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RF0RF_1RG0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2208_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RG0RF_---0RD_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RG0RF_---0RD_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RG0RF_---0RD_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2208_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RG0RF_---0RD_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2208_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RC1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2208_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB---_1RE1LD_1RG1RF_0RA0RE_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2208_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB---_1RE1LD_1RG1RF_0RA0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2208_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB---_1RE1LD_1RG1RF_0RA0RE_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2208_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB---_1RE1LD_1RG1RF_0RA0RE_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2208_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LF_0RF0RE_1LA0RG_1LB0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2208_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LF_0RF0RE_1LA0RG_1LE0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.
