(* SBC7_16854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_00 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_01 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_02 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RF0LD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_03 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RF1LA_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_04 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RF1RB_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_05 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RF1RD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_06 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RG0LD_0RE1RF_1LF1RC_0LC---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16854_07 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RA_0RE---_1LF1RE_1LG0LB_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LA_0LE---_1RF1LE_1RG0RB_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_08 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RC_0RB0LE_---1LF_0LG0LD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LC_0LB0RE_---1RF_0RG0RD_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_09 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RC_0RB0LE_1LA1LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LC_0LB0RE_1RA1RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16854_10 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RC_0RE---_1LF1RE_1LG0LB_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA0LC_0LE---_1RF1LE_1RG0RB_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_11 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_0LF1RG_0RB---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16854_12 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_13 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16854_14 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
