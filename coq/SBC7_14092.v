(* SBC7_14092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14092_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB1LB_1LA1LC_0RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14092_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_1LA1LD_0LF0RA_0RC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_1RA1RD_0RF0LA_0LC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14092_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_0LA1RF_0LB1LE_---0RG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14092_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_1LE0LF_1LA0LF_0LE1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14092_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LA0LF_0LD1RE_0RB0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A G [1] [1] [0;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_14092_05 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1RE1RG_0LF1RG_0RB1LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B G [1] [1] [0;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_14092_06 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1RE1RG_0LF1RG_1RD1LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B G [1] [1] [0;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14092_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LE_1LA0RF_0LD1RD_0RC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14092_08 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LD0LA_1LA1RE_0RD0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_14092_09 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1LF_1RE1RG_0LC1RG_0RA1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [1] [1] [0;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14092_10 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LD_1RE1LA_1LA0LF_0LG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14092_11 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD1RF_0RB0LA_0LD1RC_1RG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14092_12 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0LF_1LE0LB_0LC1LA_0RG0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0RF_1RE0RB_0RC1RA_0LG0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_14092_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LB0RG_0RE0RB_1LC1RF_1LA1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14092_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LD---_0RG0LA_1LF1LA_1RF1RA_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.
