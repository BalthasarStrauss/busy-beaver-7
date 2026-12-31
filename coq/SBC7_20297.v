(* SBC7_20297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RD_0RG0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_---0LG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LC1RA_1LC1RE_0RG0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LE1RA_1LC1RE_0RG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1RE_0RG0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_0LF---_1LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_1LF---_0RC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_1RF---_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_1LE1RG_1RA0LD_1RB0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20297_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_1RE1RA_0LA---_0LC0RB_1LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=101110 d1a=- *)
Lemma sbc7_20297_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0RA_1LE1LG_0LA1LD_0LF0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD0LA_1RE1RG_0RA1RD_0RF0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20297_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LE_0LC1RA_0RF1LE_---0LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20297_14 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD0RA_0LE---_1LG1RF_0LF0LC_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
