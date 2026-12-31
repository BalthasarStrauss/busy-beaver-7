(* SBC7_17870.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17870) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17870_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RB0LD_1LE1LF_1LB0LC_1LG0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1LB0RD_1RE1RF_1RB0RC_1RG0LC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17870_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RE0LD_0RC1LE_1LG0LF_1RA0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1LE0RD_0LC1RE_1RG0RF_1LA0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17870_02 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LA1LE_0LD0LF_0LG0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RA1RE_0RD0RF_0RG0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17870_03 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LA1LE_0LD0LF_1LG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RA1RE_0RD0RF_1RG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_04 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1LE0LF_1RA0LC_0LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RA1RD_1RE0RF_1LA0RC_0RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1LE0LF_1RA0LC_0LG1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RA1RD_1RE0RF_1LA0RC_0RG1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1LE0LF_1RA0LC_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RA1RD_1RE0RF_1LA0RC_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_07 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1LE0LF_1RA0LC_1LG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RA1RD_1RE0RF_1LA0RC_1RG1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1LE0LG_1RA0LC_0RB0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1RE0RG_1LA0RC_0LB0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1LE0LG_1RA0LC_0RC0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1RE0RG_1LA0RC_0LC0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1LE0LG_1RA0LC_1LE0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1RE0RG_1LA0RC_1RE0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1LE0LG_1RA0LC_1RA0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1RE0RG_1LA0RC_1LA0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17870_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1LE0LG_1RA0LC_1RF0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1RE0RG_1LA0RC_1LF0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17870_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LF0LD_0LE0RG_1LB1LF_0RA0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_0RF0RD_0RE0LG_1RB1RF_0LA0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17870_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_0LE0LF_1RA---_0LG0LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_0RE0RF_1LA---_0RG0RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
