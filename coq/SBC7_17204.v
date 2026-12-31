(* SBC7_17204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17204_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0RD_0RA0LB_1RD0LG_0RC---_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_17204_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE1RD_0RG0RC_0LA0LG_1RG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17204_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RB0LD_0RE1RB_0LB---_0RC0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17204_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LE0RD_0RA0LB_1RD0LG_0RC---_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_04 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0LB1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0LC1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0LC1RE_1RF---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_07 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0RA1RE_1RF---_0RC0RG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17204_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0RA1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_09 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0RA1RE_1RF0LG_0RC0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_10 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_1LB1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_11 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_1LC1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17204_12 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_1RB1RE_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1001 d1a=- *)
Lemma sbc7_17204_13 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RG0LD_1RD0LE_0RF1LE_0RC1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1LG0RD_1LD0RE_0LF1RE_0LC1RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17204_14 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LA0LD_0LE1LC_1RE1RC_0RG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
