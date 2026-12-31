(* SBC7_15158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15158_00 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0LE_1RD0LC_1RG0RF_0LC---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15158_01 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RA_0LE0RC_0LF0LD_1RF0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15158_02 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15158_03 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RG_1RE0LD_1LC1RF_0LD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_15158_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LB0LD_1LE0RA_1RB0LC_0RG1LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15158_05 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LC0LD_1RB0LE_1LF1RC_1LD1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_1RC0RD_1LB0RE_1RF1LC_1RD1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15158_06 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15158_07 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RE_0LE1RA_1RB0LF_0RC1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15158_08 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LE0RA_1LA0LD_0LD0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15158_09 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LE0RA_1LA1LB_0LD0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15158_10 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_0LC1RA_1LC1RE_0LG0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15158_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_0LE1RA_1LC1RE_0LG0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15158_12 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1LC1RA_1LC1RD_0LG0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15158_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1LC1RA_1LC1RD_0RC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15158_14 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1LC1RA_1LC1RE_0RC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
