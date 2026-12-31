(* SBC7_17251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17251_00 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LE0RD_1LB0RA_1RF0LC_---1RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17251_01 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LE0RD_1LB1RF_1RB0LC_0RE0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17251_02 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RA1LB_0RE1LD_1RA0RF_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17251_03 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RA1LB_0RE1LD_1RA0RF_0RB0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17251_04 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RA1LB_0RE1LD_1RA0RF_0RB0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17251_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_---1LD_1RE0LF_0RG1RB_1LA0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_---1RD_1LE0RF_0LG1LB_1RA0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17251_06 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RD0LB_1LB0RF_0RA0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17251_07 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17251_08 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RA0RD_1LA1LF_0LF---_1LC0LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17251_09 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE1LD_1LE1LA_1RF1RA_1LG0RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17251_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LA0LD_1RE1LC_0RC1RA_1LC0RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17251_11 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LC_---1RA_0RA0RA_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17251_12 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LC_---1RA_0RA0RA_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17251_13 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LC_---1RA_1LB0RA_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17251_14 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LC_---1RA_1LB0RA_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
