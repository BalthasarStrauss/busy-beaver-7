(* SBC7_13565.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13565) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13565_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RF_0RB0LE_1LA0RD_0RG---_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13565_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RF_0RB0LE_1LA0RD_0RG---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13565_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1RE0RE_0LB---_1RG1RE_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13565_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1RE1RC_0LB---_1RG1RE_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13565_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LD_0RF1RE_0RA1LE_0RG1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13565_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LD_1RC1RE_0RA1LE_0RG1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13565_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LD_1RC1RE_0RA1LE_0RG1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13565_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LD_1RF1RE_0RA1LE_0RG1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13565_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0RC1LD_1LA0RG_0RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0LC1RD_1RA0LG_0LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13565_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_---0LE_1LB0LE_0RG0LB_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13565_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_---0LE_1RB1LF_1LG0LC_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13565_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LC0LE_1LB0LE_0RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=011 *)
Lemma sbc7_13565_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LB_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=011 *)
Lemma sbc7_13565_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LB_0RC1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13565_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0LE0LA_1LB0LC_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
