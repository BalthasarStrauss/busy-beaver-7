(* SBC7_16748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_16748_00 : ~halts (TM_from_str "1RB1RC_1LA---_0RF0LD_1LC0LE_1RC1LG_0RG1LE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LF0RD_1RC0RE_1LC1RG_0LG1RE_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [0;0;1] [1] [0;0;0;1;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16748_01 : ~halts (TM_from_str "1RB1RC_1LA---_0RF0LD_1RE1LD_0RA1LC_1RD0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16748_02 : ~halts (TM_from_str "1RB1RC_1LA---_0RG0LD_0LE1LD_1RF0LF_0RA0LB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16748_03 : ~halts (TM_from_str "1RB1RC_1LA---_0RG0LD_0LE1LD_1RF0LF_0RA0LD_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16748_04 : ~halts (TM_from_str "1RB1RC_1LA---_0RG0LD_1RE1LD_0RA1LF_1RA0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16748_05 : ~halts (TM_from_str "1RB1RC_1LA---_0RG1RD_0RE0LD_1LF1RA_1LG0RA_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16748_06 : ~halts (TM_from_str "1RB1RC_1LA---_1LD0RC_0RE0LG_1RC1RF_1RD1RB_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16748_07 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0LD_0LD1LC_1RF0RD_1RB1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16748_08 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RE0RG_0LF0LD_0LG0RC_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16748_09 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RE0RG_0LF0LE_0LG0RC_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16748_10 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RE0RG_0LF0LF_0LG1RC_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_16748_11 : ~halts (TM_from_str "1RB1RC_1LA---_1RE0LD_1RA0LE_0RD1RF_1LF1LG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16748_12 : ~halts (TM_from_str "1RB1RC_1LA---_1RF0RD_0LD1LE_1LC0LB_1RD1RG_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16748_13 : ~halts (TM_from_str "1RB1RC_1LA---_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16748_14 : ~halts (TM_from_str "1RB1RC_1LA---_1RG0LD_0RA1LE_1LF0RA_0LC0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
