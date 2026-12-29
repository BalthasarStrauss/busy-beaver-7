(* SBC7_3478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA0RG_0RC1RD_1LE---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RA_0RC1LD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3478_02 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RA_0RC1LD_0RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3478_03 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RB_0RC0LD_1RG---_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_04 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RD_0RC1LD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3478_05 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RD_0RC1LD_0RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3478_06 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RE_0RC0LD_1RG---_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_07 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA1RG_0RC0LD_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_08 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LE1RA_1RB1LD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_09 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LE1RA_1RB1LD_0RG---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0RA0LA_1RC0LD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_11 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0RA0LA_1RC0LE_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3478_12 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0RE0LA_1RC0LE_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_3478_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0RA_1LD1LA_1LG0LF_---0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0LA_1RD1RA_1RG0RF_---0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3478_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
