(* SBC7_16769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16769_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_---0LD_1RF1LE_1LF1LA_1RG1RA_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16769_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RF1LD_0LC0LE_0RA---_0LG0RE_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16769_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LA1RD_1LE0RA_0LC0LF_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16769_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RD0LD_0RA1LE_0LC0RB_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16769_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG1LD_0LC0LE_0RA1LD_0LD---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16769_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RG1LD_0LC0LE_0RA1RD_0LD---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16769_06 : ~halts (TM_from_str "1RB1RC_1LA1RG_---0LD_1RF0LE_1LD1RE_1RB0RB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16769_07 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LC0RA_0LF0LC_1RF1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16769_08 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LC0RA_0LF0LC_1RF1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16769_09 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LC0RA_1RE1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16769_10 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE1RD_0LA---_1RF0LC_1RB0RB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16769_11 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LE1RD_1LE---_1RF0LC_1RB0RB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16769_12 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RD0LD_1RE1LC_1RF---_1RB1LF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16769_13 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD1LG_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16769_14 : ~halts (TM_from_str "1RB1RC_1LB0LC_0LD1RC_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
