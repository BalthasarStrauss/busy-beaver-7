(* SBC7_15611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15611_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LE_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RE_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15611_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15611_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LF_1RB1LE_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RF_1LB1RE_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15611_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RA1LD_0LB0LG_0RF1LA_0LA0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LA1RD_0RB0RG_0LF1RA_0RA0LE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15611_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LD_1LG0RE_1RB0RF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RD_1RG0LE_1LB0LF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15611_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0RF_1LA0LD_1RF---_1RG1RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [1] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15611_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LF_---1RE_1RB1LA_0LB0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD1RF_---1LE_1LB1RA_0RB0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15611_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RB_0LC1LB_---1RF_0RG0LF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15611_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RB_1LA1LB_---1RF_0RG0LF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15611_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RB_1LA1LB_---1RF_0RG0LF_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15611_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RB_1LE1LB_---1RF_0RG0LF_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15611_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RG_1RE1LD_0RF1RB_1RA---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15611_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1RG_1RE1LD_1RF1RB_1RA---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15611_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_0LE0LC_0RB1LF_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD---_0RE0RC_0LB1RF_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15611_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_0RE0LG_1LA0RG_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
