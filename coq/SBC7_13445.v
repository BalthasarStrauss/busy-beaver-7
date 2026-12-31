(* SBC7_13445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13445_00 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RB_1RD1RE_1RF0RG_0RA0RE_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13445_01 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RB_1RE1RA_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_13445_02 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RE_1RE1LG_0RE1RF_0RA0RC_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13445_03 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_0LE0LG_1RE0RC_0RA0RC_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13445_04 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_0LE1LD_1RE1RF_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13445_05 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RF_1RE0LG_1RC0RE_0RA0RD_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13445_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RC1LD_1LG1LE_1RF1RC_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13445_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE0LF_0LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13445_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LE_1LE1RG_1RD0RF_0LA1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13445_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE0RG_0LA1RC_0RE0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13445_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE0RG_0LA1RC_1RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13445_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE0RG_0LA1RC_1RB0LG_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13445_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE0RG_0LF1RC_1RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13445_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE0RG_0LF1RC_1RB0LG_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13445_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_0RE1RG_0LB1LF_1LC1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
