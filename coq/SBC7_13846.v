(* SBC7_13846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13846_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_0LA0RE_0RC1RD_0RF1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13846_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_1RA0RF_1RB1LA_1LG1RD_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13846_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_1RA0RF_1RF1LA_1LG1RD_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13846_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LG_0LE1RA_0RF1LD_0LA0RB_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13846_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LD_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13846_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LD_0RC0RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13846_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LD_0RG0RF_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13846_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LD_0RG0RF_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13846_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LF_0LA0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13846_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RG_1RC1LF_1LB1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LG_1LC1RF_1RB1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13846_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RB_0RF1RD_1LD1RG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13846_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF1LG_0RD0LB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13846_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF1RC_0RD0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13846_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF1RG_0RD0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13846_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RF_1RF1RG_0RD0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
