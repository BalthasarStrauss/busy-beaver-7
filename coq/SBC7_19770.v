(* SBC7_19770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19770_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RE_1LF0RC_0LG---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LE_1RF0LC_0RG---_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19770_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RE_1LF0RC_0LG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LE_1RF0LC_0RG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19770_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_1LC0RE_1LF0RC_0LG---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_1RC0LE_1RF0LC_0RG---_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_19770_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RB1RC_1LE0RG_1LF0LA_1LA1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0LB1LC_1RE0LG_1RF0RA_1RA1RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19770_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RE0RD_1RC1LA_0LF0LG_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0LE0LD_1LC1RA_0RF0RG_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110011 d1=110111 d1a=101 *)
Lemma sbc7_19770_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_0RE1LD_1LG0RF_1LF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RB_0LE1RD_1RG0LF_1RF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [1] [0;0;1] [1] [1;1;0;0;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19770_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1RA0RF_1LD1RC_0RG0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19770_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0RD_1RC1LA_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0LD_1LC1RA_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19770_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0RD_1RC1LA_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0LD_1LC1RA_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19770_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0RD_1RC1LD_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19770_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0RD_1RC1LD_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_19770_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LB_0RE1LD_1LG0RF_1RD1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RB_0LE1RD_1RG0LF_1LD1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19770_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LC_1RE1LD_0LC0LF_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RC_1LE1RD_0RC0RF_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19770_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LC_1RE1RB_0LC0LF_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RC_1LE1LB_0RC0RF_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19770_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA1LD_0RE1RB_1RC1LF_1LG---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA1RD_0LE1LB_1LC1RF_1RG---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.
