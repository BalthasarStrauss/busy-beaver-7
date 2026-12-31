(* SBC7_19782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19782_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0LG0RB_0LA0LF_1LD0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0RG0LB_0RA0RF_1RD0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19782_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0LG0RB_0LA0LF_1LD0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0RG0LB_0RA0RF_1RD0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19782_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0LG0RB_0LA0LF_1LD0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0RG0LB_0RA0RF_1RD0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19782_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_1LG0RB_0LA0LF_1LD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_1RG0LB_0RA0RF_1RD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19782_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_1LG0RB_0LA0LF_1LD0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_1RG0LB_0RA0RF_1RD0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19782_05 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_1LG0RB_0LA0LF_1LD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_1RG0LB_0RA0RF_1RD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19782_06 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_1LG0RB_0LA0LF_1LD0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_1RG0LB_0RA0RF_1RD0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19782_07 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_1LG0RB_0LA0LF_1LD0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_1RG0LB_0RA0RF_1RD0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19782_08 : ~halts (TM_from_str "1RB1LE_1LC1RC_0LE1RD_0RB0RC_1RD0LF_0RA1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19782_09 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LE1RD_0LG0RC_0RB0LF_0RD---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19782_10 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD0LB_0LF0LA_1RF0RD_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19782_11 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19782_12 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19782_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1RD_0RB1RC_0LG1LF_1LC1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1LD_0LB1LC_0RG1RF_1RC1LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19782_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1RD_0RE0LB_0LF0RC_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_0RA1LD_0LE0RB_0RF0LC_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
