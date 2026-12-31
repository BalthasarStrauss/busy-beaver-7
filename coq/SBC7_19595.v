(* SBC7_19595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19595_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19595_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LD_0LE0RC_1RA0LF_1RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19595_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA1LC_1RE1LG_0LD0LF_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0LA1RC_1LE1RG_0RD0RF_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19595_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0RA_0LE0LG_1LA1RC_1RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19595_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0RA_0LE0LG_1LA1RC_1RE1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19595_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0RA_0LE1LG_1LA1RC_1RE0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19595_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0RA_0LE1LG_1LA1RC_1RE1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19595_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0RA_0LE1LG_1LA1RC_1RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19595_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0RA_0LE1LG_1LA1RC_1RE1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19595_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19595_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0LF0LG_0RC0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0RF0RG_0LC0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19595_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0RB1LE_0RG0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0LB1RE_0LG0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19595_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LF_0LG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RF_0RG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19595_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LF_0RF0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RF_0LF0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19595_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LF_0RG---_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RF_0LG---_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
