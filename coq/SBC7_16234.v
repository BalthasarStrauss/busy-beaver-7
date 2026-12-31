(* SBC7_16234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16234_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RF_0RE---_1LF0RC_0LC1RG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA0LF_0LE---_1RF0LC_0RC1LG_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16234_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LC0RG_0RD0LF_0LD1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1RC0LG_0LD0RF_0RD1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16234_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RF_1RC0RG_0LB0LA_0LE---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16234_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RF_1RC0RG_0LB0LA_0LE---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16234_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RF_1RC0RG_0LB0LA_0LE---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16234_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RF_1RC0RG_0LB0LA_0LE---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16234_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RF_1RC0RG_0LB0LA_0LE---_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16234_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD---_1RE0RG_1RG0LF_1RA1LF_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16234_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LD_0RA1LF_0LD---_1LG0LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RD_0LA1RF_0RD---_1RG0RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16234_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LF_0LA1RC_1LD0LG_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RF_0RA1LC_1RD0RG_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16234_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LG_0LA---_0LF0RG_0RC0LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RG_0RA---_0RF0LG_0LC0RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16234_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RA_1LA0LC_1LF0RF_0LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LA_1RA0RC_1RF0LF_0RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16234_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RD_0LA0LG_0LF---_1LC0RE_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LD_0RA0RG_0RF---_1RC0LE_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16234_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RD_0LA0LG_0LF---_1LC0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LD_0RA0RG_0RF---_1RC0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16234_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RD_0LA0LG_0LF---_1LC1LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LD_0RA0RG_0RF---_1RC1RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.
