(* SBC7_18069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_00 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RE_1LB0RF_0LA1RB_0RG---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18069_01 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_1RC1LG_0LF0RF_1LD1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18069_02 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD0RG_1LE0RE_1RC1LA_0RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0RF0LG_0RG0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18069_04 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LB0LD_1LE0RE_1RF0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_05 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA---_0RF0LA_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_06 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA---_0RF0LG_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_07 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0LA_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18069_08 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0LF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_09 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0RG_0RC1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18069_10 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD0RG_0RC1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_11 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD1RE_0LA0RF_0RD1RG_0RC1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18069_12 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RA_0LE0LC_1RA1LE_1RG---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_13 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA---_0RF0LA_0LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18069_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_0RD0LF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
