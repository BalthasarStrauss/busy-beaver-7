(* SBC7_19149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19149_00 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_0RF1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19149_01 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1LC1RE_1LB---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19149_02 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1RB1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19149_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1RF0RE_1LD---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19149_04 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LB_1RF1RE_1LB---_0LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19149_05 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_1LC0LE_0RC0RA_1LE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19149_06 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_1LC0LG_0RC0RA_1LE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19149_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_1LC1RE_0RC0RA_1LE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19149_08 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_1LC1RE_0RC0RA_1LE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19149_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RC_0LG1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19149_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RC_0LG1RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19149_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RC_1RB1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19149_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RC_1RB1RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19149_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RC_1RB1RF_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19149_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE1LC_1RF1RC_1RB1RF_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
