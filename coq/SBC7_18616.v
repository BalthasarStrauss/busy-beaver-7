(* SBC7_18616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18616_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18616_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA1RG_0RC1LD_1RB0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18616_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA1RG_0RC1LD_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18616_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RA_1RD1LF_---0LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18616_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RA_1RD1LF_---0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18616_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RA_1RD1LF_---0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18616_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RA_1RE1LF_---0LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18616_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RA_1RE1LF_---0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18616_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LB1RA_1RE1LF_---0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18616_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LC1RF_0LF0LB_1RG1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_18616_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RE_0LA---_0RF0LG_1LD1RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_18616_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_0LA---_0RF0LG_1LD1RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18616_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_0LE1RG_1LA1RE_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18616_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1LA0LG_1LA1RD_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18616_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1LA0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
