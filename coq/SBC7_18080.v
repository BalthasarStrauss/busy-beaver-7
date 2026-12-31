(* SBC7_18080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18080_00 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD1RD_1LA0RG_---1RF_1RD0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18080_01 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_0LF1RE_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18080_02 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_0LF1RG_1RD0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18080_03 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1LA0RG_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18080_04 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1LA1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18080_05 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_0RA0LF_1LB0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18080_06 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_0RA0RA_1LB0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18080_07 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB1LG_0RA0LD_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18080_08 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RG_0RF0LA_0RD1RC_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18080_09 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RG_1RC0LA_0RE1LB_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18080_10 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RG_1RE0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18080_11 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0LF_1LE0RB_1RC0LA_0RE0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18080_12 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1RF_1RE0LB_1LE0LC_1RG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18080_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1RF_1RE1LA_1LA0LC_1RG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18080_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA0RG_1LF0RF_1RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
