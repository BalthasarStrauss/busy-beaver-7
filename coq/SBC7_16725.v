(* SBC7_16725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16725_00 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16725_01 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16725_02 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RA_0LA0RE_0RF0LC_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16725_03 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LA0RE_1RB0LF_1LG---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RA0LE_1LB0RF_1RG---_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=011 d1=010 d1a=- *)
Lemma sbc7_16725_04 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_1RA1LE_1LC0LF_1LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_1LA1RE_1RC0RF_1RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_05 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RE_0LA0RE_0RG0LF_0LB---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_06 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RF_0LA0RE_0LB0LE_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_07 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RF_0LA1RE_---0LF_0RC1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LF_0RA1LE_---0RF_0LC1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16725_08 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RF_0LA1RE_---0LF_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_09 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RF_0LE1RB_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_10 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RF_1RE0RG_---1LF_1RB0LA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16725_11 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD1RF_1RE1LF_0LF---_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_12 : ~halts (TM_from_str "1RB1RC_0RC0LE_0LD1RA_1RE0LD_1LF0RF_0RG0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16725_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_0LD1RA_1RE0LD_1LF0RG_---0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16725_14 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_0LE1LE_1LF---_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
