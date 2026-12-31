(* SBC7_16855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_00 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_01 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_02 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_03 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_04 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_05 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_06 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_07 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_08 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16855_09 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16855_10 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA0RD_0RG1RE_0LF---_0RC0LD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16855_11 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LD0RA_0RE---_1LF1RE_1LG0LB_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RD0LA_0LE---_1RF1LE_1RG0RB_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16855_12 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LG0RA_0RE0LF_1LF1RE_1LD0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RG0LA_0LE0RF_1RF1LE_1RD0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_16855_13 : ~halts (TM_from_str "1RB1RD_1LC0LA_1RC0RA_1LE0RE_0RG0LF_0LB---_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16855_14 : ~halts (TM_from_str "1RB1RD_1LC0LA_1RF1LD_0RE0RG_0RF0LB_0LB0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
