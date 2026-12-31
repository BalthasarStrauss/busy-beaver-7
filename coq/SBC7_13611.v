(* SBC7_13611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE0LD_1LF1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE1LF_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE1LF_1LF1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE1RF_1LF1RG_0LA---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE1RF_1LF1RG_0LA---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE1RF_1LF1RG_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RB1RD_0RE1RF_1LF1RG_0LA---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13611_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RC1LA_1LE0RF_1LA0LF_1RB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LC1RA_1RE0LF_1RA0RF_1LB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13611_08 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RC1LA_1LE0RF_1LA0LF_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LC1RA_1RE0LF_1RA0RF_1LB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13611_09 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RC1LA_1LE0RF_1LA0LG_1RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LC1RA_1RE0LF_1RA0RG_1LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13611_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RC1LA_1LE0RF_1LA1LG_1RB0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LC1RA_1RE0LF_1RA1RG_1LB0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13611_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
