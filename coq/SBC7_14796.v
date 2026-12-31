(* SBC7_14796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14796_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LG_1LA1LE_0LB0RE_0LC1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD0RG_1RA1RE_0RB0LE_0RC1RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14796_01 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LG_1LA1LE_0LB0RE_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD0RG_1RA1RE_0RB0LE_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14796_02 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0LG_1LA1LE_0LB0RE_0LC1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD0RG_1RA1RE_0RB0LE_0RC1LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14796_03 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0RG_0RE0LD_1LF1RA_0LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14796_04 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_0RE0LD_1RF1RA_0LB---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14796_05 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_0RE1RG_1RF1RA_0LB---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14796_06 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RG_---1LE_0LF0RE_1LA0LE_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14796_07 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RG_---1LE_0LF1LA_1LA0LE_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14796_08 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0LA_1RB1LE_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0RA_1LB1RE_0RA1RF_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14796_09 : ~halts (TM_from_str "1RB0RD_1RC1RB_1RD0LE_0LC1RF_0LB1LE_0RG0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14796_10 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0RF_0RG1LE_1LA0LA_1RA1RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14796_11 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0RG_---1LE_1LA1RF_0LB0LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14796_12 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LB0RG_1LE---_0LA0LF_0RD0LC_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14796_13 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LB0RG_1LE---_0LA0LF_1RE0LC_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14796_14 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LD0LA_1RG1LE_1LG0LF_0LD---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LD_0RD0RA_1LG1RE_1RG0RF_0RD---_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
