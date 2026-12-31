(* SBC7_13371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13371_00 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1RG_0RE0LF_0RF0RD_1LB1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C D [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_01 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD0LF_1LA0RG_0LF1RC_1RD1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_02 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1LB_1LE1RF_0LF0RC_1RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_03 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1LB_1LE1RF_0LF0RG_1RC0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_04 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1LE_1LA0LB_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_0LD1RE_1RA0RB_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_05 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1LE_1LA0RD_0LF0RD_1RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_0LD1RE_1RA0LD_0RF0LD_1LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_06 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1LE_1LA0RD_0LF0RD_1RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_0LD1RE_1RA0LD_0RF0LD_1LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_07 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1RF_1LA0LA_1RF---_1LG0RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13371_08 : ~halts (TM_from_str "1RB0LC_0LA0RE_0RD1RF_1LA0LG_1RF---_1LG0RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_09 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0RA_1LA0LB_---0RF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0LA_1RA0RB_---0LF_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13371_10 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0RA_1LA0LF_1RD0RE_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0LA_1RA0RF_1LD0LE_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_11 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LD_1LA0LB_0LG0RF_1RE0RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RD_1RA0RB_0RG0LF_1LE0LF_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13371_12 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LD_1LA1RF_1RC0RE_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_13 : ~halts (TM_from_str "1RB0LC_0LA0RE_1RD0LD_0RE0LD_1RF---_1LG0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13371_14 : ~halts (TM_from_str "1RB0LC_0LA0RE_1RD0LD_0RE0LD_1RF---_1LG0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
