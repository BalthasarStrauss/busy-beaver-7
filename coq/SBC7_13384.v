(* SBC7_13384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13384_00 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_0RF0RF_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_0LF0LF_1LD0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13384_01 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_1LB0RF_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_1RB0LF_1LD0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13384_02 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LG_1LA0LB_1LB0RF_1RD0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RG_1RA0RB_1RB0LF_1LD0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13384_03 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1RC_1RB0LC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13384_04 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1RC_1RB0LC_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13384_05 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1RC_1RB0LC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13384_06 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1RC_1RB0LC_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13384_07 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LC_0LE1RF_1RF0RG_1RA0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13384_08 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LC_0RE1RF_0LF---_1RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13384_09 : ~halts (TM_from_str "1RB0LC_0LA1RF_0LD1LC_1RE1RF_1RB---_1RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_13384_10 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD0LB_1RE0LA_0RF0RD_1LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1RD0RB_1LE0RA_0LF0LD_1RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13384_11 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD---_1LE1LD_0LC0LF_1LG0RA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1LD---_1RE1RD_0RC0RF_1RG0LA_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13384_12 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1RE_0RE---_1LA0LB_1RB0RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13384_13 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1RE_0RE0RG_1LA0LB_1RB0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13384_14 : ~halts (TM_from_str "1RB0LC_0LA1RG_0RD1RC_1LE0RG_0LF---_1RA0LA_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
