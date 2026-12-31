(* SBC7_17587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17587_00 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LE1RB_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RE1LB_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17587_01 : ~halts (TM_from_str "1RB0LC_0LC1LD_0LF1RD_0RE0LA_1LC0LG_0RA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RD_0RF1LD_0LE0RA_1RC0RG_0LA1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17587_02 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LB1RD_1RE0LE_0RF0LA_1LC1RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RB1LD_1LE0RE_0LF0RA_1RC1LD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17587_03 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1LF_1RE1LA_1LA0RF_1RE0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1RF_1LE1RA_1RA0LF_1LE0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17587_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0RD_1LA0RE_1RD1LF_0LG---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_1RB0LD_1RA0LE_1LD1RF_0RG---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17587_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD1LF_1LE---_1RA0RF_0LG1LC_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD1RF_1RE---_1LA0LF_0RG1RC_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17587_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LB0RD_1LE0RE_0LF1LG_1LA---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RB0LD_1RE0LE_0RF1RG_1RA---_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_17587_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB---_1LG0RE_0RF0RG_1RC0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB---_1RG0LE_0LF0LG_1LC0RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17587_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_1LE1RE_0RF0LG_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_1RE1LE_0LF0RG_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17587_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD---_1RE1RB_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD---_1LE1LB_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17587_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1RG_0RE0LG_1RC0LF_0LD---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1LG_0LE0RG_1LC0RF_0RD---_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G C [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17587_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LE_0LC0RG_1LF0LA_1LB---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RE_0RC0LG_1RF0RA_1RB---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17587_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LF_0LE---_1RA1RC_1LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RF_0RE---_1LA1LC_1RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17587_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LF_1RB0RE_1RC---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA1RF_1LB0LE_1LC---_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17587_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RE_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LE_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
