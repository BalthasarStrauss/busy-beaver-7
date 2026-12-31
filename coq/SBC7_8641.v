(* SBC7_8641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_8641_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_0LA1LD_1LF0RG_0LA0LD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LE_0RA1RD_1RF0LG_0RA0RD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8641_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_0LE1RG_0RF1LD_0LA0RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_8641_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LC0RA_0LF1RF_0LG0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_8641_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LC0RA_0LF1RF_0LG0RE_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_8641_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LC0RA_0LF1RF_1LE0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0LA0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0LA0LB_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0LA0RF_0RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8641_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0LA1LB_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0LA1RD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0LA1RF_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0RF0LB_0RG1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LD_0RF1RD_0RG1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8641_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LE_0LA1LB_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8641_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LA0LE_0LA1RF_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
