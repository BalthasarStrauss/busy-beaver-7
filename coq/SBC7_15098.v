(* SBC7_15098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_15098_00 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LG0RD_0RE0LC_1LF1LA_1LC---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0RG0LD_0LE0RC_1RF1RA_1RC---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;1;0;1] [1;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_01 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RD1LB_1LE1RF_0LF---_1RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15098_02 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RD1RC_1RE0LF_0LD1RA_1LD1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_03 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_04 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_05 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_1LE---_1RB0LB_1LD1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_1RE---_1LB0RB_1RD1LG_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_15098_07 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_0LE---_1LF1LE_0LC1LB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_0RE---_1RF1RE_0RC1RB_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_15098_08 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_0LE---_1LF1LE_0RF1LB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_0RE---_1RF1RE_0LF1RB_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15098_09 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15098_10 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LE0RD_1LB0LB_1RF0LF_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_1RE0LD_1RB0RB_1LF0RF_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_11 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_12 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RD---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_13 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1RF1RC_0LD1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15098_14 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1RF1RC_1LE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
