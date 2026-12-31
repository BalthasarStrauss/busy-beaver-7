(* SBC7_19397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19397_00 : ~halts (TM_from_str "1RB1LC_0LA1LE_1LD0LD_1LE1LC_1LF0RG_1LA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1RD0RD_1RE1RC_1RF0LG_1RA1LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19397_01 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD1LF_1LA0RE_0LC0RA_1LG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_1LD1RF_1RA0LE_0RC0LA_1RG---_0RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19397_02 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD0LA_0LE---_1LA0LF_0RF1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RF_0RD0RA_0RE---_1RA0RF_0LF1LG_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19397_03 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD1LE_---0LE_1RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19397_04 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RD---_1LF0RE_1RD0LF_1LB1RF_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_0LD---_1RF0LE_1LD0RF_1RB1LF_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19397_05 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD0RD_0LE1RF_1RF1RB_0RC0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD0LD_0RE1LF_1LF1LB_0LC0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19397_06 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0RF_1LF0RE_0RC0LE_---1LA_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0LF_1RF0LE_0LC0RE_---1RA_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19397_07 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LD0RD_0LE1RF_1LA1LB_0RC0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RD0LD_0RE1LF_1RA1RB_0LC0LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19397_08 : ~halts (TM_from_str "1RB1LC_0LA1RC_0LD0RE_1LE1RG_1RF1LC_1LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19397_09 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD0RB_1LF1LE_0RB---_0LG0LF_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD0LB_1RF1RE_0LB---_0RG0RF_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19397_10 : ~halts (TM_from_str "1RB1LC_0LA1RC_1RD0RE_1LG0LE_1RG1LF_1LD---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LC_1LD0LE_1RG0RE_1LG1RF_1RD---_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19397_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19397_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19397_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_0RF0LG_1LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_0LF0RG_1RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19397_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_0RF1LE_1LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_0LF1RE_1RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
