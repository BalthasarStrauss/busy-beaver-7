(* SBC7_19586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19586_00 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_0LF1LE_1RE0LA_1LG0RG_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RA1LC_0RF1RE_1LE0RA_1RG0LG_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_01 : ~halts (TM_from_str "1RB1LD_1LC---_1LD0RD_0LF0LE_0RF0LD_1RG1LC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1RD0LD_0RF0RE_0LF0RD_1LG1RC_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_02 : ~halts (TM_from_str "1RB1LD_1LC---_1RA0LD_1RE1RF_1RC0RE_1RG1LF_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_03 : ~halts (TM_from_str "1RB1LD_1LC---_1RD0RA_1LE0RF_1RA0RG_1RE0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_04 : ~halts (TM_from_str "1RB1LD_1LC---_1RD0RA_1LE0RF_1RA0RG_1RE0LB_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19586_05 : ~halts (TM_from_str "1RB1LD_1LC---_1RF0RD_1LG0LE_0LC1LB_1RD1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_06 : ~halts (TM_from_str "1RB1LD_1LC---_1RF1RA_1RG0LE_0RF0RB_0LB0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19586_07 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LA1RC_0LF0RE_0LG1RF_0RB0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_0RA1LC_0RF0LE_0RG1LF_0LB0RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19586_08 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LA1RC_0LF0RE_0LG1RF_0RB0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_0RA1LC_0RF0LE_0RG1LF_0LB0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19586_09 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LA1RC_0LF0RE_1LG1RF_0RB0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_0RA1LC_0RF0LE_1RG1LF_0LB0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19586_10 : ~halts (TM_from_str "1RB1LD_1LC0LA_1RD1LB_1LC1RE_---0RF_1LG0RG_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1LD1RB_1RC1LE_---0LF_1RG0LG_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_11 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RE1RA_1RF0LB_1LC0RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_12 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RE0RA_0LB---_0LA0RF_1RG0LC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_13 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RE0RA_0LB---_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19586_14 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RE0RA_0LB---_0LA0RF_1RG1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
