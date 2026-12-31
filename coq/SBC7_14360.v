(* SBC7_14360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14360_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0LD_0RE0LE_0RF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0RD_0LE0RE_0LF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_01 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0LF_0RG0LE_1RB1LC_0RD---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0RF_0LG0RE_1LB1RC_0LD---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_02 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RD_0LA0RE_0LF1LE_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LD_0RA0LE_0RF1RE_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_03 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RD_0LF0RE_0LF1LD_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LD_0RF0LE_0RF1RD_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_04 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RD_0LF0RE_0LF1LE_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LD_0RF0LE_0RF1RE_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_05 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_---0LE_1RB1LC_0LA0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_---0RE_1LB1RC_0RA0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_06 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_---0LE_1RB1LC_0LE0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_---0RE_1LB1RC_0RE0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_07 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0LE0RB_0RF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0RE0LB_0LF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_08 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0RA0LE_0RF1LC_0LA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0LA0RE_0LF1RC_0RA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_09 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0RA0LE_1RB1LC_0LA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0LA0RE_1LB1RC_0RA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14360_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0RE0LE_1RB1LC_0LE0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0LE0RE_1LB1RC_0RE0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14360_11 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RG_---0LE_1RB1LF_1LA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LG_---0RE_1LB1RF_1RA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14360_12 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14360_13 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14360_14 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RE_---0LE_0RF1RF_0LA0RB_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
