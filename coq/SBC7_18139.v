(* SBC7_18139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18139_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18139_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RB0RF_1RE0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18139_02 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1LA1LB_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18139_03 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1LA1RE_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18139_04 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_0RA0LD_0RE---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18139_05 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_0RA0LF_1LB0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18139_06 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RG_1RC0LA_0RE0LF_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18139_07 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RG_1RC0LA_0RE1LB_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18139_08 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RG_1RC0LA_0RE1LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18139_09 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_1LE0RG_1RC0LA_0RE1RC_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18139_10 : ~halts (TM_from_str "1RB0LC_0RC0LA_1RD1LE_1LB0RG_0RF1RA_---1RC_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18139_11 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RE_1LB0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18139_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RG_1RE1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18139_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0RF_0LE0LC_1RF0LC_1RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18139_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD0LG_1LE1RA_1LF1RB_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
