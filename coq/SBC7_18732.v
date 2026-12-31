(* SBC7_18732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18732_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RF_0LE1LE_1LA---_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18732_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RF_---1RE_1LA0LD_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18732_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RF_1LA1RE_---1LA_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_03 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RF_0RE0LF_1RF---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RF_1RE0LF_1RF---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18732_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE0LF_1RF---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18732_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE1LA_1RF---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18732_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE1LG_1RF---_1LA1RF_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_0RE0LD_1RF---_1LA0LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_0RE0LD_1RF---_1LA0LG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_0RE0LD_1RF---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_11 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_0RE0LF_1RF---_1LA0LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18732_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_1RE0LA_0LA---_1LA0LG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18732_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1LG_1LE0RA_0RA0LF_1LG---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18732_14 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1LG_1LE0RA_0RE0LF_1LG---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
