(* SBC7_15314.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15314) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15314_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RA0LG_0RF0RF_1RD1RG_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15314_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD1LD_1LA0RG_0RF0RB_0LB---_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15314_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA1RD_1RF0LE_0LF0RB_1LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15314_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LB_0RA0LF_---0LF_0LG0RD_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1RB_0LA0RF_---0RF_0RG0LD_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15314_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LB_0RA0LG_---0LF_0RG0RD_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1RB_0LA0RG_---0RF_0LG0LD_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15314_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LC_1LE---_0RA0LF_0LG0RE_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1RC_1RE---_0LA0RF_0RG0LE_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15314_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE1LD_1LC---_0RA0LF_0LG0RE_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RE1RD_1RC---_0LA0RF_0RG0LE_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15314_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE1LD_1LC---_0RA0LF_0LG0RE_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1RE1RD_1RC---_0LA0RF_0RG0LE_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15314_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA1RD_1RF0LE_0LF0RB_1LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15314_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0LB_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15314_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB1LD_1LA0RF_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15314_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LD0LD_1RE1LB_1RA1LB_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15314_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LD0LD_1RE1LB_1RA1LG_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15314_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE1LB_1RA1LB_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15314_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LB1RE_0RD0LA_0RG0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
