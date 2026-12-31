(* SBC7_15648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15648_00 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LE0LD_0LE0LA_1RF1RC_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15648_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_0LB1RF_0RD1RG_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15648_02 : ~halts (TM_from_str "1RB1LC_1LC1RF_---0LD_1LE1RB_1RE1RA_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15648_03 : ~halts (TM_from_str "1RB1LC_1LC1RF_---0LD_1LE1RB_1RE1RA_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15648_04 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LA1LD_0LE1RA_1RA---_0RB0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15648_05 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LA1LD_0LE1RA_1RA---_0RB0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15648_06 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LA1LD_0LE1RA_1RA---_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15648_07 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0LD_0LE0RA_1LA0LD_0LF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LF_0RD0RD_0RE0LA_1RA0RD_0RF0LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15648_08 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0RA_0LE0RA_1LA0LD_0LF0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LF_0RD0LA_0RE0LA_1RA0RD_0RF0LG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15648_09 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0RA_0LE0RG_1RF0LF_0RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15648_10 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0RD_0RB0LB_1RD1RG_0RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15648_11 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0RD_0RB0LB_1RD1RG_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15648_12 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LF0LD_0RE1LC_0RB0LG_1RE0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15648_13 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LF0RD_---0RE_0LB0RG_1RG0LA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15648_14 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LF0RD_0RB0LE_0RB0RG_1RD0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
