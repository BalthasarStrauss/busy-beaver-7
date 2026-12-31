(* SBC7_20177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20177_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_1RG0RF_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20177_01 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE1RA_0LF0RG_1RC0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20177_02 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LE_1LE1RA_0LF0RG_1RC0LA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20177_03 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RD_0RG0LE_1LF1RE_1RA0LD_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20177_04 : ~halts (TM_from_str "1RB1RD_1RC---_1LA1RE_0LG1LE_0RF0LD_1RC0RB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20177_05 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RF_0LE0LA_0RF1LE_1RG0LC_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20177_06 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1LG_1LE0RA_0LB1RF_1LC1RF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD1RG_1RE0LA_0RB1LF_1RC1LF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20177_07 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1LG_1LE0RA_0LF1RE_0LA1RG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD1RG_1RE0LA_0RF1LE_0RA1LG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20177_08 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1LG_1LE0RA_0LF1RE_1RC1RG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD1RG_1RE0LA_0RF1LE_1LC1LG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20177_09 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_0RE0RC_1RF0LG_1LE1RC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20177_10 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_0RE0RC_1RF0LG_1LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20177_11 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LB0LG_0RE0LD_1RF---_1LC0RB_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20177_12 : ~halts (TM_from_str "1RB1RD_1RC0LA_0RD0LE_1LE1RA_0LB0RF_0RG0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20177_13 : ~halts (TM_from_str "1RB1RD_1RC0LA_0RD0LE_1LE1RA_0LB0RF_0RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20177_14 : ~halts (TM_from_str "1RB1RD_1RC0LA_0RD1LG_1LE1RA_0LB0RF_---0LD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
