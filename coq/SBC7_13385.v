(* SBC7_13385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13385_00 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD0RG_0RE---_0RF0RD_1LB1RC_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13385_01 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD1LB_0RE---_0RF0RD_1LB1RC_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13385_02 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD1LB_0RE0RF_1LC0RD_1LB1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13385_03 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD1LB_0RE1LA_0RF0LC_1LF1RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LG_1LD1RB_0LE1RA_0LF0RC_1RF1LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13385_04 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD1LB_0RE1RA_0RF0RD_1LB1RC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13385_05 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD0RC_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD0LC_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13385_06 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD0RG_1RE1LF_1LE1LD_1LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD0LG_1LE1RF_1RE1RD_1RA---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13385_07 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD0RG_1RE1LF_1LE1LD_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD0LG_1LE1RF_1RE1RD_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13385_08 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD0RG_1RE1LF_1LE1LD_1LA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD0LG_1LE1RF_1RE1RD_1RA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13385_09 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD1RB_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD1LB_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13385_10 : ~halts (TM_from_str "1RB0LC_0LB0RC_0RD1LE_1LE1RG_0LF0RB_0LG---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13385_11 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RE_0LE0RA_0RF1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13385_12 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RE_0LE0RA_0RF1RC_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_13385_13 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RE_1LA0LG_1RF---_1RD0RG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD1LE_1RA0RG_1LF---_1LD0LG_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13385_14 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD1RF_1LE0LC_1RC0RE_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.
