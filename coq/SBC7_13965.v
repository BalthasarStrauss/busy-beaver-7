(* SBC7_13965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13965_00 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RA_0LA1RF_0RC1LD_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13965_01 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RA_0LE1LB_1RG0RF_0LC0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13965_02 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RA_0LE1LG_1RG0RF_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13965_03 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0LA0LG_1RA0RF_0LC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13965_04 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0LA0RB_1RA0RF_0LC0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13965_05 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0LA0RB_1RA0RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13965_06 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0LA0RF_1RF0LB_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13965_07 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0LA0RF_1RF0LB_0RD1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13965_08 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0RB---_1RF1RG_1LF0LA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13965_09 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0RB---_1RF1RG_1LG0LA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13965_10 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RE_0RB1RG_1RF1RC_1LF0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13965_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RF_0LA---_0RC0LD_1LB0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13965_12 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RF_0LA0RE_0RC0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13965_13 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RF_0LA0RE_0RC0LB_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13965_14 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0LA_1LB0RF_1LA0LD_1RG---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD0RA_1RB0LF_1RA0RD_1LG---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
