(* SBC7_15767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_00 : ~halts (TM_from_str "1RB1LD_1LC0LD_0LE0RA_0RB0RF_1RA0LA_1RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_01 : ~halts (TM_from_str "1RB1LD_1LC0LD_0LE0RA_0RB0RF_1RA0LA_1RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_02 : ~halts (TM_from_str "1RB1LD_1LC0LD_0LE0RA_0RB0RF_1RA0LA_1RG---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_03 : ~halts (TM_from_str "1RB1LD_1LC0LD_0LE0RB_0RB0RF_1RA0LA_1RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_04 : ~halts (TM_from_str "1RB1LD_1LC0LD_0LF0RA_0LE0RG_0RC1RC_1RA0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_05 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RA0RF_0LG---_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_06 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RA0RF_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_07 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RA1RF_0LG---_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_08 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RA1RF_0LG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_09 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RF0LF_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_10 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RG0RA_0LE0RC_1RF0LA_0LG---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15767_11 : ~halts (TM_from_str "1RB1LD_1LC0LE_1LE1RA_0RE0RD_1RC0LF_0LG0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_1RE1LA_0LE0LD_1LC0RF_0RG0RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15767_12 : ~halts (TM_from_str "1RB1LD_1LC0LF_---0RA_0LE0LB_1RA1RF_0LG0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_---0LA_0RE0RB_1LA1LF_0RG0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LA0RA_0LE0RC_1RA0RF_0LC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15767_14 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LA0RA_0LE0RC_1RA0RG_1RE0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
