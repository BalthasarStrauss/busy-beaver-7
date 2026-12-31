(* SBC7_13752.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13752) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LE_1RB0LB_1RD0RE_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_0RE0LB_0LA0RF_1RC0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_1RB1LE_0LB0LG_0LD0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0RF_1LB1RE_0RB0RG_0RD0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_1RB1LE_0LB0LG_0LD0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0RF_1LB1RE_0RB0RG_0RD0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_1RB1LE_0LB1LG_0LD0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0RF_1LB1RE_0RB1RG_0RD0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_1RB1LE_0LB1LG_0LD0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0RF_1LB1RE_0RB1RG_0RD0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_1RB1LE_0LB1LG_0LD0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0RF_1LB1RE_0RB1RG_0RD0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13752_07 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0LF_1RB1LE_0LB1LG_0LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0RF_1LB1RE_0RB1RG_0RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13752_08 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RA_1LE0LD_1RE0RB_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13752_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RA_1LG0LE_1LA---_1RG0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0101 d1a=01 *)
Lemma sbc7_13752_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_0LB0RE_1LF---_1LG0RB_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_0RB0LE_1RF---_1RG0LB_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;1] [1;0;1;0] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13752_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RD_1RB1LE_0LF1LG_1LA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_0RE0LB_0LA0RF_1RC0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB1LE_0LB0LG_0LD0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1RF_1LB1RE_0RB0RG_0RD0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13752_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1LF_1RB1LE_0LB0LG_0LD0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1RF_1LB1RE_0RB0RG_0RD0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
