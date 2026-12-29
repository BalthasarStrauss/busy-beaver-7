(* SBC7_1146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1146_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RE0RG_0RC0RG_1RA0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1146_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RE1LC_0RC0RG_1RA0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1146_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RE1LC_0RC0RG_1RA0RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1146_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RE1LC_0RC1RG_1RA0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1146_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RE1LC_0RC1RG_1RA0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF1LD_1LA1LD_---1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE0LA_0RF---_0LA1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE0LA_0RF---_0LA1RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE0LA_0RF---_0LA1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE0LA_0RF---_0LA1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RC0LD_1RE0LA_0RF---_0LA1RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1010 d1a=- *)
Lemma sbc7_1146_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF0LD_1LA1LD_1RA1RC_---1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF0RD_1RA1RD_1LA1LC_---1LG_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1146_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RG0LD_1RE0LA_0RF---_0LA1RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1146_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_0LF0LC_1RC1LF_0RG0RB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1146_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_0RB0LC_1RC0LF_1LF0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
