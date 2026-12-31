(* SBC7_13461.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13461) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RB_1LE---_1RF0RF_1RC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RB_1LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_0LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_1RB1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_1RC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_1RG1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13461_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1RE0LC_1RB0RF_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13461_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RF_1LE---_1RF0RF_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13461_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RG_1RE1RG_1RB0RF_0RB---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13461_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB---_0RE0RA_1LF0RE_1LG0LA_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB---_0LE0LA_1RF0LE_1RG0RA_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_13461_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_0LF0RE_1RB0RF_1RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RA_0RF0LE_1LB0LF_1LG---_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_13461_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LA_0LF0RE_1RB0RF_1RG---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RA_0RF0LE_1LB0LF_1LG---_1LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.
