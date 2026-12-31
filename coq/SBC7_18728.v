(* SBC7_18728.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18728) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18728_00 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RF_1LE1RB_0LB1RA_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18728_01 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RF_1LE1RG_0LB0LF_0LD0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18728_02 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RF_1LE1RG_0LB0LG_0LD---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18728_03 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RF_1LE1RG_0LB1LC_0LD0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18728_04 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD0RF_1LE1RG_0LB1LC_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18728_05 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LE_1LE0LF_0LB0RF_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18728_06 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LE_1LE0LF_0LB0RG_0RA---_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18728_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1LG_1RE1RF_1LA---_0RA0RC_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_18728_08 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0RA_1RE1LD_1LC0RG_1LA0RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_18728_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LB1RG_1RE1LC_1RD1RF_0RA0RE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_18728_10 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LB1RG_1RE1LC_1RE1RF_0RA0RE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18728_11 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LD1RE_1LB1RD_1RF---_0RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18728_12 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_0RC1LE_0LA1RG_0LD0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LE_0LC1RE_0RA1LG_0RD0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18728_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_1LB1RC_1RF---_0RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18728_14 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RE_1LB1RD_1RF---_0RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
