(* SBC7_18612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_18612_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_0LA1RG_1LD0LC_1RA1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=110100 d1a=1 *)
Lemma sbc7_18612_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_0LA1RG_1LD0LC_1RA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18612_02 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA---_0RC1LD_0RG1LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18612_03 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA0RB_0RC1LG_0RD1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18612_04 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA0RG_0RC1LD_0RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18612_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1LF_0RA0RF_1LA1RE_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18612_06 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1LF_0RA0RF_1LA1RE_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18612_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18612_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18612_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18612_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA1RG_0RC1LD_1LB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18612_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0LG_1LA0RE_1RC1LF_1RC0LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18612_12 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD0RB_1RE0LA_0RF1LG_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18612_13 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD0LF_0LA1LF_0RC1LD_0RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18612_14 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RA_0LA0LF_0RC0LB_---0RG_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
