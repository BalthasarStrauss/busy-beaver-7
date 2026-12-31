(* SBC7_16294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16294_00 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0LG_0RF0RE_1LF0LB_0LA0RC_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0RD0RG_0LF0LE_1RF0RB_0RA0LC_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=101 *)
Lemma sbc7_16294_01 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LF_0RF0LA_0LA1LE_0RG0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=101 *)
Lemma sbc7_16294_02 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LF_0RF0LE_0LA1LE_0RG0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16294_03 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LG_1LG0RE_0LF0LB_0RD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0RD1RG_1RG0LE_0RF0RB_0LD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16294_04 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1RG_0LF0RE_1LC0LG_1RA0RE_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16294_05 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1RG_0LF0RE_1LC1RC_1RA0RE_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16294_06 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LE_1LE1RA_0LF0RG_0LA0RE_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16294_07 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LE_1LE1RA_0LF1RF_0LG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16294_08 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LG_1LE1RA_0LF1RF_0LG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16294_09 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF0LG_1RE0LA_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16294_10 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF1LG_0LA0RE_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16294_11 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RF_0LE0LE_0LF1RG_1RA0RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16294_12 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RG_1LE1RA_0LF1RE_0LA0LA_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16294_13 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LD1RA_0LF1RF_0LA0RE_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16294_14 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RE_1RE0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.
