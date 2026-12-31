(* SBC7_14008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14008_00 : ~halts (TM_from_str "1RB0LE_1LC---_0LA1RD_1RF1RC_1LG0LF_0RG0RB_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14008_01 : ~halts (TM_from_str "1RB0LE_1LC---_0LB1LD_1LE0LF_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14008_02 : ~halts (TM_from_str "1RB0LE_1LC---_0LB1LD_1LE1RA_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14008_03 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_0LE0LB_1RD0RF_1RG1LD_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RD1RC_0RE0RB_1LD0LF_1LG1RD_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_04 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE0LC_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_05 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE0LE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_06 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_07 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_1LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_08 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_09 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE1RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_10 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_1RG0RF_1RE1RA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_11 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_1RG0RF_1RE1RA_1LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14008_12 : ~halts (TM_from_str "1RB0LE_1LC---_0LD1LC_1RD1RE_1RG0RF_1RE1RA_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14008_13 : ~halts (TM_from_str "1RB0LE_1LC---_0LE1LD_0RA0LB_1LF0RG_1LG1LB_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RE1RD_0LA0RB_1RF0LG_1RG1RB_1LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14008_14 : ~halts (TM_from_str "1RB0LE_1LC---_0LF0LD_0RE1LA_1LC0RG_1RD1LE_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
