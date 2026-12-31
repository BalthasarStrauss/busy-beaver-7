(* SBC7_19971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_00 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LA0RD_0RG0LE_1RF---_0RB0LC_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RA0LD_0LG0RE_1LF---_0LB0RC_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19971_01 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LD1LA_1LE0LA_0LF0RE_1RA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_0RD1RA_1RE0RA_0RF0LE_1LA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_02 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1RD_0RE0LB_1LF0RG_1LA---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_03 : ~halts (TM_from_str "1RB1LG_1LC0RC_0LE1RD_0RE0LD_1LF0RG_1LA---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_0LE0LD_1RF1RB_0RA0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE0LF_1RE0RA_1LE---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE1LF_1RF0LD_0RC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE1LF_1RF0LD_0RE0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_08 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE1RF_1RF0LD_0LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_09 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE1RF_1RF0LD_0LE0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1LE1RG_1RF0LD_---0RA_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1RE0LD_0LF0RA_---1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_12 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA0LD_1RE0LD_0LF0RG_---1LD_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19971_13 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA1RD_0LE1LE_1RF0LE_0LD0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19971_14 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RA1RD_1RE1LE_1RF0LE_0LD0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
