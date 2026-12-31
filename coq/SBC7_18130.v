(* SBC7_18130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18130_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0RC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18130_01 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0RC0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18130_02 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0RC1LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18130_03 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF0RD_0RC1RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18130_04 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1RG_1RF1RB_0RC0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18130_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RF_0LE---_0RG0LF_1RE1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18130_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_0LE0RC_1RA1LC_1RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18130_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0RE_1LE1RA_0LF0RG_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB0RF_0LA1LA_1RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB0RG_0LA0RF_1LB0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RF_0LA0LD_0RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_11 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RF_0LA0LD_0RG---_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_12 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RF_0LA0RF_0RG0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_0LB1RG_0LA0RF_1LF0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18130_14 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RA_1LC0RF_0LA0RF_1RG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
