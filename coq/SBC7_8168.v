(* SBC7_8168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_00 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RE_1RB0LG_0RF0LA_1RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8168_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RE_1RB1RE_0RF0LA_0LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_0RB0LE_0LA---_0RG0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_0RB1RE_0LA0LE_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_04 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RE_---0LA_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RE_---0LA_0RG0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RE_---0LA_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_07 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RE_---0LA_0RG1LD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RE_---0LA_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RF_---0LA_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB1RF_---0LA_0RG0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011100 d1=011110 d1a=01111 *)
Lemma sbc7_8168_11 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD---_1LA1RB_0RF0LF_0LG0RE_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD---_1RA1LB_0LF0RF_0RG0LE_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8168_12 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD0LB_0LB1RF_0LA0RD_0RE0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8168_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD0LB_0LB1RF_0LA0RD_0RE1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8168_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD0LE_0LA1RE_0RF0RG_1RA---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
