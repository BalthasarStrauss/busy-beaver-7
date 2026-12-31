(* SBC7_18082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18082_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RA_1RB0RF_0RG---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RA_1RB0RF_0RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RA_1RB0RF_0RG---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RE_1RB0RF_0RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE0LG_1RB0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18082_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RA_1RB0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LB_1RE1RB_1RB0RF_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_1RE1RE_0RG0RF_0RB---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18082_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_0LF1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18082_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1RE1RB_0LF0RF_0RB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18082_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0LG_1RF1RA_1RB0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18082_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1RF_1RB0RD_1LB1RC_0LG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18082_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LG_0LE1RD_1RA0RC_1RE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18082_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LE_1LE---_0LB0LF_1RA1RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_18082_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LG_1RE---_0RF0RC_1RA1RD_0LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [0] [0] [0] [1;1;0] [1;1;1] [1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.
