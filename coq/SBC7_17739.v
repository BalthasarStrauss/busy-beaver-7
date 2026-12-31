(* SBC7_17739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17739_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA0RF_0RA1LA_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA0LF_0LA1RA_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_17739_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA0RF_0RA1LA_0LD1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA0LF_0LA1RA_0RD1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17739_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA1LA_0RA1LA_0LD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA1RA_0LA1RA_0RD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17739_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LA1LD_0RA1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RA1RD_0LA1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17739_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1RB1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1LB1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17739_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1RD1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1LD1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1LA1LE_1RB1RE_0LC1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_1RA1RE_1LB1LE_0RC1RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RB0RG_0LC1LG_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LB0LG_0RC1RG_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RB1LC_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LB1RC_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RB1LC_0LC1LG_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LB1RC_0RC1RG_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RB1RF_0LC1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LB1LF_0RC1RG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RF1LC_0LC1LG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LF1RC_0RC1RG_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE---_1RF1LC_0LC1LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE---_1LF1RC_0RC1RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17739_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0LG_1RB1LC_0LC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0RG_1LB1RC_0RC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17739_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE0LD_0LC0LG_1LA1LG_0RA0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE0RD_0RC0RG_1RA1RG_0LA0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
