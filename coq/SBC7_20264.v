(* SBC7_20264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20264_00 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_0LG0RA_1LB0RF_0LB1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_0RG0LA_1RB0LF_0RB1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20264_01 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_0LG0RA_1LB0RF_0LB1LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_0RG0LA_1RB0LF_0RB1RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20264_02 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_1LG0RA_1LB0RF_0LB1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_1RG0LA_1RB0LF_0RB1RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20264_03 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_1LG0RA_1LB0RF_0LB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_1RG0LA_1RB0LF_0RB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20264_04 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD0LF_1LG0RA_1LB0RF_0LB1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD0RF_1RG0LA_1RB0LF_0RB1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_20264_05 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1LG_1LA1LE_0LG0RF_---0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1RD1RG_1RA1RE_0RG0LF_---0RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_20264_06 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_0RF0LC_---0RC_0LB1RG_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20264_07 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LD1RA_1RC0LC_---1RF_0RD0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A E [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20264_08 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0LD_0LB0LA_0RF---_0RC1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20264_09 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1LE_1LE---_0RG0LF_1RG1LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20264_10 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD0RF_0LF1LA_1RC0RE_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20264_11 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD0RF_1LE1LA_0RG0RB_1RA1RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20264_12 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD0RF_1LE1LA_1RC0RB_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20264_13 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD0RF_1LE1LA_1RC0RB_1RA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20264_14 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB1RG_1RA1LC_1RF0RG_---1RB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.
