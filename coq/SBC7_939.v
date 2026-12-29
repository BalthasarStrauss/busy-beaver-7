(* SBC7_939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_00 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RG0LE_1LB0RA_0LD1LE_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1LG0RE_1RB0LA_0RD1RE_1LC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RG0LE_1LB0RA_0LD1LE_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1LG0RE_1RB0LA_0RD1RE_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_939_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LA_0LG0RE_0RC0LF_0LD0RG_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RA_0RG0LE_0LC0RF_0RD0LG_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_939_03 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RF_0LB1LE_0LA1LE_0RC0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_939_04 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RF_0LB1LE_0LA1LE_0RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_939_05 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RF_0LB1LE_0LA1LE_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_939_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RF_0LB1RE_0LA1LE_0RC0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_939_07 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RF_0LB1RE_0LA1LE_0RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_939_08 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RF_0LB1RE_0LA1LE_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_0LF0RE_0RC1LA_1RE1LD_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_939_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LB_1RE0RG_1LC0RG_1LG1LE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RB_1LE0LG_1RC0LG_1RG1RE_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_11 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE0LD_1LF1RA_0LC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE1LF_1LF1RA_0LC0RG_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE1LG_1LF1RA_0RD0RF_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_939_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LD_0RE1RE_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
