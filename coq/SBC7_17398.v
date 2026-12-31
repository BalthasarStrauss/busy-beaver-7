(* SBC7_17398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17398_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1LB0LE_1RG0RF_---0RA_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RA_1RB0RE_1LG0LF_---0LA_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_0RE0LF_0RF1RE_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_0LE0RF_0LF1LE_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RA_0LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LA_0RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LG_1RB0RF_1RB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RG_1LB0LF_1LB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA1RF_1RB0RA_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA1LF_1LB0LA_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA1RF_1RB0RE_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA1LF_1LB0LE_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RB0RE_0LA---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LB0LE_0RA---_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17398_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1LE_1RB1LB_1LF0LG_1LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD1RE_1LB1RB_1RF0RG_1RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17398_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_09 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0LG_0LE0LB_1RF1RE_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0RG_0RE0RB_1LF1LE_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17398_10 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0LG_1RE---_0RF0LC_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0RG_1LE---_0LF0RC_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17398_11 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA0RF_0LB1RG_0LE1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA0LF_0RB1LG_0RE1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_17398_12 : ~halts (TM_from_str "1RB0LC_1LB1LA_1LD0RE_1LE0LG_1RF1RA_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_1RD0LE_1RE0RG_1LF1LA_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01000 d1=11000 d1a=1 *)
Lemma sbc7_17398_13 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LD0LB_1RE0RG_1RF---_1LB0RG_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RD0RB_1LE0LG_1LF---_1RB0LG_1LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [0;1;0;0;0] [1;1;0;0;0] [1;1;1;0;1] [1] [0;1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17398_14 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RD1RD_1LE0RD_0LF0LB_0RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_1LD1LD_1RE0LD_0RF0RB_0LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
