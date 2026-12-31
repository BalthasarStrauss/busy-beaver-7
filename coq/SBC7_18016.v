(* SBC7_18016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18016_00 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RE0RD_0RB1RC_1LC0LF_1LA1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18016_01 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RE0LD_1LA0RF_1RF---_1RD1RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_18016_02 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RE1RD_1RE0RE_1LF1RC_0LG1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18016_03 : ~halts (TM_from_str "1RB0LD_0LC1LF_---0LD_1RE1LB_1RA0RF_1LG1RE_0LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18016_04 : ~halts (TM_from_str "1RB0LD_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18016_05 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LA1RD_1LA0RC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18016_06 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RA0LD_1LA1RD_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18016_07 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RB1RD_1LA0RB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18016_08 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA0LD_1RE1RB_0RB1LD_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18016_09 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LA1RC_1RE1RG_0RB1LA_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18016_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LF_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18016_11 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RD_1RE0LB_0RG1LF_---0LA_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18016_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LC1RD_1RE1LB_1LF0RG_---0LA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18016_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LE_1RF0LB_0RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18016_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LE_1RF0LB_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
