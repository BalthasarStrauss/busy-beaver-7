(* SBC7_18128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18128_00 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RA_1LB1RF_0LA0RE_0RG---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18128_01 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RE_1LB1RF_0LA1RB_0RG---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18128_02 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD---_1LE0RF_0LE1LA_0RG0LA_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF0LA_0RG0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18128_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF1RD_1RA0RB_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18128_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1RF_0RD1RB_0RG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18128_06 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LB0LD_1LE0RE_1RF0LC_0RC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_07 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0RE_0LA0RF_1LA0LC_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_08 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA---_0RF1RA_1LA0RG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_09 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0LF_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_10 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0RG_0RC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18128_11 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0LB_0LE1RF_0RG---_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0RC_0LF0RG_1LE1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18128_13 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1LD_0LE1RF_0RG---_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18128_14 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RE_0LA---_1LC0RF_1RA0RG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
