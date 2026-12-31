(* SBC7_9290.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9290) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9290_00 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RD_0LA0RB_0LF---_1LG0LD_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LD_0RA0LB_0RF---_1RG0RD_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9290_01 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_0LF0LB_0RC0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_0RF0RB_0LC0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9290_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_0LF0LB_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_0RF0RB_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9290_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_0LF0LB_0RC0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_0RF0RB_0LC0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9290_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA0RG_---0LA_0LF0LB_0RC0LG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA0LG_---0RA_0RF0RB_0LC0RG_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9290_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RD_0RF0LA_0LA1LG_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1LB_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1RD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1RD_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1RD_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1RD_0RG1RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1RD_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_12 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LA1RF_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9290_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_0LF1RD_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9290_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_---0LA_1RB1RD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
