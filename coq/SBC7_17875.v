(* SBC7_17875.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17875) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_17875_00 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LA_1LE0RA_1LB1LD_1LG1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RA_1RE0LA_1RB1RD_1RG1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17875_01 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LD_0RE0RA_1LF1LG_1RE0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RD_0LE0LA_1RF1RG_1LE0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17875_02 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LE_1LE0RA_1LB0LD_0LG0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RE_1RE0LA_1RB0RD_0RG0RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17875_03 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LE_1LE0RA_1LB0LD_0LG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RE_1RE0LA_1RB0RD_0RG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17875_04 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LE_1LE0RA_1LB0LD_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RE_1RE0LA_1RB0RD_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17875_05 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LE_1LE0RA_1LB0LD_0LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RE_1RE0LA_1RB0RD_0RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17875_06 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LE_1LE0RA_1LB0LD_0LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RE_1RE0LA_1RB0RD_0RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17875_07 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17875_08 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LA0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RA0RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17875_09 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LA1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RA1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17875_10 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LA1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RA1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17875_11 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_1RD0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_1LD0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17875_12 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_1RD0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_1LD0RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17875_13 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_1RD1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_1LD1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_17875_14 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_1RD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_1LD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
