(* SBC7_18008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18008_00 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RF_1RE1RG_0RA1LC_1LA0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18008_01 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD0RB_1RE1LA_0LD1LC_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18008_02 : ~halts (TM_from_str "1RB0LC_0LC---_0LD1LC_1RD1RE_1RA0RF_1RE0RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18008_03 : ~halts (TM_from_str "1RB0LC_0LC---_1LG1LD_1RE0LA_1RF1RD_1LD0RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_18008_04 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD1LC_0RE1RB_1LG1RF_0RG1LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A E [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18008_05 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1LE---_1RF0RF_0LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18008_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_1LC0LE_1LA0RG_1RE---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_18008_07 : ~halts (TM_from_str "1RB0LC_0LC1LE_1RD1LC_0RE1RB_1LG1RF_0RG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A E [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18008_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RB0RF_1RE1RG_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18008_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA1RF_1RF---_0RA0RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18008_10 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_0LF1RG_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18008_11 : ~halts (TM_from_str "1RB0LC_0LC1RF_0RA1LD_0LE0RB_1LA1RE_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18008_12 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_0RA0LD_1LB0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18008_13 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_0RA0RA_1LB0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18008_14 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD0LC_1RE0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
