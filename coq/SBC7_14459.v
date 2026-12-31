(* SBC7_14459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14459_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RE_---0LE_0LA1LF_0LA0LC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LE_---0RE_0RA1RF_0RA0RC_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14459_01 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RG_0RF0LE_---1LF_0LA0RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LG_0LF0RE_---1RF_0RA0LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14459_02 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD1RG_1RC0LE_---1LF_0LA0RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD1LG_1LC0RE_---1RF_0RA0LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14459_03 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0RC_1LE0RA_---0LF_1LE0LA_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14459_04 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0RC_1LE0RA_---0LF_1LE0LA_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14459_05 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0RC_1LE0RA_---0LF_1LE0LA_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_14459_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD1RG_0RE0RF_1LF---_0LA1RC_1LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14459_07 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14459_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD0RB_1LA0LD_0RF0RC_1RD---_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00 d1=01 d1a=011 *)
Lemma sbc7_14459_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD1RG_0RE---_1RF0RD_1LG0LE_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0] [0] [0;0] [0;1] [0;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14459_10 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0RA0RE_1RD1RF_1LA0LD_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14459_11 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0RA0RE_1RD1RF_1LG0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14459_12 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0RA0RE_1RD1RF_1RG0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14459_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0RB1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14459_14 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RF_1LA0LB_0LF0RA_0RA0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
