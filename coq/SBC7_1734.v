(* SBC7_1734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1734_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0RD_1RA1RC_0LC0LG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1734_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0RD_1RA1RC_0LC0LG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1734_02 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0RD_1RA1RC_0LC1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1734_03 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0RD_1RA1RC_0LC1LG_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1734_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LE_1RA1RG_0LC0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1734_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LE_1RA1RG_0LC0RD_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1734_06 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RA1RC_0LC0LD_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1734_07 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RA1RC_0LC0RD_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1734_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RA1RC_0LC0RD_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1734_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RA1RC_0LC1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1734_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RF1RC_0LC1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1734_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RF1RC_0LC1RA_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1734_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1RE_1RA0RD_1LE1LG_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1734_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1RE_1RA0RD_1LE1RG_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_1734_14 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1RE_1RA0RD_1LG1LC_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.
