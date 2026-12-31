(* SBC7_19165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19165_00 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0LF_1LE0RC_1RA1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19165_01 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0LF_1LE0RC_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19165_02 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0LF_1RC1LE_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19165_03 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RF_1LA0LF_0RE1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19165_04 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RG_1LF0LG_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19165_05 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RG_1LF1LA_0RE0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19165_06 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RG_1LF1LA_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19165_07 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RG_1LF1LF_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19165_08 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0RB_0LA0LE_1LF1LC_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0LB_0RA0RE_1RF1RC_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19165_09 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0LF_1LE0RC_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19165_10 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0LF_1RC1LE_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19165_11 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LG_1LE0RE_1LA1RF_0RD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RG_1RE0LE_1RA1LF_0LD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19165_12 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD---_1LE1LB_1RD1RA_1LG0LF_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19165_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0LE1LD_1RE1RA_0LB1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19165_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD0LG_1LB0RE_0RF---_1LD1LA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
