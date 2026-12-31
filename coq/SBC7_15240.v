(* SBC7_15240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15240_00 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1RA_0LE0LA_1RF0RD_1LD0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15240_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RD_---1RE_0RA0LF_1LB1LF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15240_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RF_1LA0LB_0LF0RA_0RA0LC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15240_03 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RE_---0LC_0LE1LF_1LG0RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LE_---0RC_0RE1RF_1RG0LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15240_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LB0RG_0RA1RF_1LC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15240_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LB0RG_0RA1RF_1LC0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_15240_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RB_1LE0RE_0RA0LF_0LD0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15240_07 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_0LB1LE_1LA0LC_0RA0RB_0LG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15240_08 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_0RD1LE_1LA0LC_0RA0RB_0LG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15240_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_15240_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RE_1LA1LE_1LD1LC_1RA0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD0LE_1RA1RE_1RD1RC_1LA0RE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15240_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RE_1LB1LD_---1RF_0RA0LD_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15240_12 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0RF_1LB1RE_1LC0LE_1RA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15240_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD0LF_1LE1RG_0LB0RC_1LE---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_15240_14 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD0RA_1LE1RC_0LF0RC_0RA0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
