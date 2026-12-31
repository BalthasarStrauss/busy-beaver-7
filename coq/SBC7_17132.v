(* SBC7_17132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_00 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_0RG1RA_0RD0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_01 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_0RG1RA_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_02 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_0RG1RA_0RD0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_03 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_0RG1RA_0RD0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_04 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_1RG1RA_0RD0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_05 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_1RG1RA_0RD0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17132_06 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1RC_1RE0LC_1RG1RA_0RD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17132_07 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17132_08 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17132_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17132_10 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RE1LD_1LB0RF_0RD0LG_0LC1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_1LE1RD_1RB0LF_0LD0RG_0RC1RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17132_11 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LE1LD_0LB0LD_1RA1LB_0RG---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1RE1RD_0RB0RD_1LA1RB_0LG---_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17132_12 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LG1LD_1LE0RB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17132_13 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RE1LD_1LE---_0RA1LG_0RB0LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LE1RD_1RE---_0LA1RG_0LB0RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17132_14 : ~halts (TM_from_str "1RB1RF_0LC0RC_0LB1LD_1LE0LC_1RA0RC_1RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
