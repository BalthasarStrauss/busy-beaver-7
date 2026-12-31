(* SBC7_18093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18093_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RG_1LA1RD_1RF1LB_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18093_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LB0LD_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18093_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0LB_1LA0LF_0RF1RG_0RA1LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18093_03 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LC1RD_1RE1LG_1LF0RB_---0LA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18093_04 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RG_1RE0LC_0LF1LA_1LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18093_05 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RA_0RB0RC_1RF0LA_0RG0RF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18093_06 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_0RB1LC_1RF0RA_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18093_07 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0LD_1RC1LC_1RF0RD_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18093_08 : ~halts (TM_from_str "1RB0LD_1LC0LA_1RE0RD_0LC1LB_1RG1RF_1RC0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_18093_09 : ~halts (TM_from_str "1RB0LD_1LC0LB_0LG0RD_0RF1RE_1RD---_0RB0RG_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18093_10 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RD0LD_0LE0RG_0RF0RE_0LB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18093_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LF0RB_0RE0LF_1RC0RE_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18093_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE0LF_1RC0RE_1LG1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18093_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0RB_0RE1LF_1RC0RE_1RG---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18093_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF0RB_0RE1RG_1RC0RE_1LA0LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
