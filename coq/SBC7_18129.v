(* SBC7_18129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18129_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD---_1LE1RD_1RF0LD_1RG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18129_01 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA1LG_1LE1RB_0LC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18129_02 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0LG_0RF---_1RA0LG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18129_03 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_0RD0LA_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18129_04 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA1LB_0RF---_1RA0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18129_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD1LA_0LE0RA_1LF1RE_0LB0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18129_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_1RG---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18129_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD0RF_1RG1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18129_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA1RE_0LA0RB_0RD1RF_1LG---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18129_09 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_1RB0LC_0RC1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18129_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_1RB0RD_---0RG_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18129_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RF_1RB0RG_1RA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18129_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA0RG_1RF0RD_0RC0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18129_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1LE_1RB1RF_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18129_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LD1RE_0LA1LF_1RB0RD_---1RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
