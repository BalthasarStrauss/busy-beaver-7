(* SBC7_12588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_---0LD_1RE1RF_0RF1LB_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_01 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RG0LD_1RE1RF_0RF---_0LA1RC_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LA0RB_---0RF_1RG0RD_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_03 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LF0RD_---0RE_0LB0RG_1RG0LA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12588_04 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF0LD_1LG0RG_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF0RD_1RG0LG_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12588_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LG1RD_1LE---_0RA0LF_1RA0RD_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_06 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_1LB1LF_0RD0LA_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_1RB1RF_0LD0RA_0LG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12588_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LE1LD_1LB0RF_1RD---_0LA1RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RE1RD_1RB0LF_1LD---_0RA1LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG1RD_0LE0RG_0LF0RD_1LA---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG1LD_0RE0LG_0RF0LD_1RA---_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_0RF1RD_0LG1RF_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12588_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_1LC1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12588_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LA_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12588_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LB_0RG---_0LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_1LF1RB_0RC1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12588_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RG_0LG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
