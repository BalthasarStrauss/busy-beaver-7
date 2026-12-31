(* SBC7_15241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_15241_00 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD0RA_1LE1RC_0LF0RC_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15241_01 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD1LE_1LE1RB_0LB0RA_0LG---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15241_02 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LC0RD_1RA0LE_1LB1RE_---1LD_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15241_03 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LC1LD_0RB1LE_0LF0RA_1RD0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15241_04 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_1RE1LC_---0RB_---0RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15241_05 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RA_0RE0LD_0LC1LB_1LA---_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15241_06 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RE_1RG0LC_0LF0LC_1LG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15241_07 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RE_1RE0LC_1LD1RB_0RD0RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1;1;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15241_08 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD---_0RE0RA_0LF0LF_0LA1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15241_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LC1RA_1LC1RE_---0RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15241_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LE1RA_1LC1RE_---0RA_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_15241_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_1LC0RF_0LD0LE_1RG---_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G F [0] [1] [0] [1] [1;1;1;0] [0;1;1;0] [0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15241_12 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15241_13 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD---_1LG1RE_0RA0LF_1LA1LE_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15241_14 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD---_1RE1RE_0RA0LF_1LA1LE_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
