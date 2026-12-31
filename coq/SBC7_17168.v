(* SBC7_17168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17168_00 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1RF0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17168_01 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE0RG_1RF0LB_0RC---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17168_02 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE1LA_1RF0LB_0RC0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17168_03 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17168_04 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17168_05 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LB_0LE---_1LA0LE_1LB1LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_17168_06 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LD_0LE1RF_0LA0RF_1LC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [0] [1] [1] [1] [0;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_17168_07 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LD_0LE1RF_0LA0RF_1LC0RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F D [0] [1] [1] [1] [0;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17168_08 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LE_0LC---_1LA1LB_1LB1LC_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17168_09 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LE_0LE---_1LA1LB_0RB1LB_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17168_10 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LE_0LE---_1LA1LB_0RB1RD_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17168_11 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LE_1RE---_1LA0LE_1LB1LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17168_12 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0RC_1RE0RA_0LA1LD_1LG---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17168_13 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RE_1LE1RA_1RC0LF_1LC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_17168_14 : ~halts (TM_from_str "1RB1RF_0RC1LA_0LD1LG_1LE0LB_0RA1LC_0LB0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RA_0RD1RG_1RE0RB_0LA1RC_0RB0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
