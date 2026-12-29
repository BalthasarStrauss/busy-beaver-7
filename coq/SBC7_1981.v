(* SBC7_1981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_1981_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_0RE1RE_1RA0RD_1LG1LC_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1981_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1LE1RG_0RC1LE_1RD0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1981_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1RD1RE_1RA0RG_0LD1LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=- *)
Lemma sbc7_1981_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1RE0RA_1RA0RD_0RA1LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_1981_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1RE0RE_1RA0RD_1LC0LG_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1981_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_0RE0LE_0LA1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1981_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_0RE0LE_1LG1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=1 *)
Lemma sbc7_1981_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1LE0RF_1RE1RF_1RA0RD_1LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1981_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1LE1RF_1RD1LE_1RA0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1981_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1LE1RF_1RD1LE_1RA0RD_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1981_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1LE1RF_1RD1LE_1RG0RD_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_1981_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RD1RE_0RF0RD_1RA1LG_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1981_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RE0RA_1RF1RF_1RA0RD_0LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1981_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RE1LD_0RF1RF_1RA0RE_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1981_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1RE_0LE0RA_1RF1LD_0RC0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
