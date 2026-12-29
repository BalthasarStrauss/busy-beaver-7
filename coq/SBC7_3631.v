(* SBC7_3631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3631_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3631_01 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3631_02 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG0RA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3631_03 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3631_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG0RB_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3631_05 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG0RE_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3631_06 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1RG1RD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3631_07 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1RA1LD_0RB0LD_0RB0RG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3631_08 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1RA1LD_0RB0LD_0RB0RG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3631_09 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1RA1LD_1RG0LD_0RB0RG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_3631_10 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LA_1LC0RF_0RG1LD_1RE0LC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;1;0;1;0;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_3631_11 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LA_1LC0RF_0RG1LD_1RE1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;1;0;1;0;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3631_12 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1RE0RG_1LF0LG_0LA0LA_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3631_13 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1RE0RG_1LF0LG_0LA0RG_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3631_14 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1RE0RG_1LF0LG_0RC0LA_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
