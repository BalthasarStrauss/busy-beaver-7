(* SBC7_15790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15790_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LC0LA_1LE0LA_1RF1RE_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15790_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0LA_1LE0LA_1RF1RE_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15790_02 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0RG_1RE0LD_0LA1RF_0LF0RB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15790_03 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15790_04 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15790_05 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RB_0RE0RG_1LF0LE_0LG0LA_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15790_06 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RF_0RE0RG_1LF0LE_0LG0LA_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15790_07 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1LG_0RE0LF_1LF0RF_0LC1LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD1RG_0LE0RF_1RF0LF_0RC1RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15790_08 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RE_0LA1LD_0RC0RF_0LD0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15790_09 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1RE_0LF0RC_0RD1RG_1RG0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15790_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1RE_0LF0RC_0RD1RG_1RG0LF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15790_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1LE0LA_1RF0RA_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15790_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1LE0LA_1RF0RA_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15790_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD---_1LE0LA_1RF0RA_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15790_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD---_1LE0LA_1RF0RA_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
