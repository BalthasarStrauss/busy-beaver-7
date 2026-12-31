(* SBC7_19105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19105_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LE1LD_1LC0LC_1LF0RF_1LG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0RE1RD_1RC0RC_1RF0LF_1RG1LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19105_01 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LE1LD_1LC0LC_1LF1LG_1RA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0RE1RD_1RC0RC_1RF1RG_1LA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19105_02 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD0LC_0LE1RA_1LA1LG_1RC1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD0RC_0RE1LA_1RA1RG_1LC1LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19105_03 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RG1RD_---1LE_1LA0LE_1RC1LG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0LG1LD_---1RE_1RA0RE_1LC1RG_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19105_04 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RG1RD_1LB1LE_1LA0LE_1RC1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0LG1LD_1RB1RE_1RA0RE_1LC1RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19105_05 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE1LD_1LC0LC_1LF0RF_0LG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE1RD_1RC0RC_1RF0LF_0RG1LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19105_06 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE1LD_1LC0LC_1LF0RF_1LG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE1RD_1RC0RC_1RF0LF_1RG1LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19105_07 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE1LD_1LC0LC_1LF1LG_1RA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE1RD_1RC0RC_1RF1RG_1LA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19105_08 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LG1RD_1RF1RE_0LB---_0RC1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_19105_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RC1LD_1LE1LB_1RA1LA_0RE0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LC1RD_1RE1RB_1LA1RA_0LE0RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19105_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RD1LD_1LE1LB_1RA1LA_0RE0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LD1RD_1RE1RB_1LA1RA_0LE0RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19105_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RA1LD_1LE0LC_1LC1LF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1LA1RD_1RE0RC_1RC1RF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19105_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0LA0RE_1RF0LG_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19105_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0LA1RE_1RF0LG_0RD0LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19105_14 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD0LB_0LA1RE_1RF0LG_0RD1RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
