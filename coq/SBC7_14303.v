(* SBC7_14303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14303_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1LB0LE_1LA0RA_1LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1RB0RE_1RA0LA_1RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14303_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14303_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14303_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14303_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC0LE_1LA0RA_1LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC0RE_1RA0LA_1RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14303_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC1LD_1RC1LE_1LA0RF_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC1RD_1LC1RE_1RA0LF_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14303_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RB_1RC0LE_1LA1LC_0LD0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LB_1LC0RE_1RA1RC_0RD0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14303_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_0LB1LE_---1LA_1LB0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LG_0RB1RE_---1RA_1RB0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14303_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LF1LE_---1LA_1LB0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LG_1RF1RE_---1RA_1RB0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14303_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RG_0RB1RE_1LE0LA_1LB0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14303_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_1LA0RE_1RD1RG_1LA1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14303_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_1LA0RE_1RD1RG_1LA1RF_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14303_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_1LA0RE_1RF1RG_1LA1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14303_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD---_1LA0RE_1RF1RG_1LA1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14303_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_1RE---_0LA0RA_1LG0RC_1LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
