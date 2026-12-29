(* SBC7_7977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RD1RF_1RG1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF---_1LG0RB_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7977_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7977_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0LA_0LA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7977_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7977_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LF1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_7977_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RD_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_7977_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RD_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_7977_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RF_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7977_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7977_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
