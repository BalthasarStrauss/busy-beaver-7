(* SBC7_13768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13768_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG1LA_0LA---_0RB0LD_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13768_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG1LA_0LA---_0RB1RE_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13768_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG1LA_0LA---_0RG0LB_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13768_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG1RA_0LF---_0RB0LC_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13768_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0RC1LA_0LA1LG_0RB1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13768_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LA1RC_1LB---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13768_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LA1RC_1LB---_0RA0RG_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13768_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LA1RD_1LB---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13768_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LF0LE_0RB0LC_0RE0LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13768_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LG1LA_0LA---_0RB1RE_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13768_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_0LF1RA_1RC---_0RC0LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13768_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LA1RC_1LF---_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13768_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1LA1RD_1LF---_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13768_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LF_1LD1LF_0RG---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RF_1RD1RF_0LG---_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13768_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LC1LA_0LB0LF_1LD1LF_0RG---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RC1RA_0RB0RF_1RD1RF_0LG---_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
