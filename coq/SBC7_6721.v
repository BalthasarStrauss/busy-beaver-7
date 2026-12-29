(* SBC7_6721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6721_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_0RF1LC_1LE0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6721_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_1RF1LC_0LE0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6721_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1RE_1RF1LC_0LE0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6721_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LA0LD_1RF---_0RC0RC_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6721_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE0LD_1RF0LD_0RC0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6721_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE0LD_1RF0LD_1LE0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6721_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1LF_1RF0LD_0RC0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6721_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1RE_0RF0LD_0LB0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6721_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1RE_0RF0LD_1LE0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6721_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1RE_0RF1RC_0LB0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6721_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1RE_0RF1RC_0LB0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6721_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_1RC1RE_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6721_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_1RE0RC_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6721_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_1RE1RE_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6721_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_1RE1RF_1RG0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
