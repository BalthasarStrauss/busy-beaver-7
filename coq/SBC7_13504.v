(* SBC7_13504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13504_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RD_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LD_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13504_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13504_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RB0LF_0LF1LD_0LG0RF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD---_1LB0RF_0RF1RD_0RG0LF_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13504_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_1RE1LF_0RA0RB_1LG0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011101 d1=000101 d1a=- *)
Lemma sbc7_13504_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LA_1LB---_1RG1LF_1RB0RF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RA_1RB---_1LG1RF_1LB0LF_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1] [0] [0;1;1;1;0;1] [0;0;0;1;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13504_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LE_0LE0LC_0RF0RG_1RB0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13504_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_0RB1LB_1RF0LG_1RB0RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13504_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1LB0LG_0RD1LF_1RB0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RA_1RB0RG_0LD1RF_1LB0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111 d1=101 d1a=- *)
Lemma sbc7_13504_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LD_0LB0LG_1LF1RA_1LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RD_0RB0RG_1RF1LA_1RC0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [1] [0] [1;1;1] [1;0;1] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13504_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1LB0LA_1RB0RB_1LG0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RF_1RB0RA_1LB0LB_1RG0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13504_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RB1RA_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13504_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RB1RA_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13504_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RD1RA_0RF0RG_1RB---_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13504_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RD1RA_0RF0RG_1RB---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13504_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RD1RA_0RF0RG_1RC---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
