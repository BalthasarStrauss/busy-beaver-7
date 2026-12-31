(* SBC7_19781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19781_00 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE0RC_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE0LC_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19781_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE1LE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE1RE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19781_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1RC1LE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1LC1RE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19781_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE0RG_0LB---_0RG0LA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19781_04 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE0RG_0LB---_1RF0LA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19781_05 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE0RG_0LB---_1RF0LA_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19781_06 : ~halts (TM_from_str "1RB1LE_1LC1LF_0RD1RC_1LE0RG_0LB---_1RF0LA_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19781_07 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0RD_1RC1RD_---1LF_1LG0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0LD_1LC1LD_---1RF_1RG0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19781_08 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RA1LD_1RE0LF_0LF0RC_1LB0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_1LA1RD_1LE0RF_0RF0LC_1RB0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19781_09 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RA1LD_1RE0LF_0LF0RC_1LB0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_1LA1RD_1LE0RF_0RF0LC_1RB0RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19781_10 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RA1LD_1RE0RA_0LF0RC_1LB0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_1LA1RD_1LE0LA_0RF0LC_1RB0RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19781_11 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RE1RD_0LA0RB_0LF1LD_1LG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0LE1LD_0RA0LB_0RF1RD_1RG0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19781_12 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_---0RB_0LA0LF_0RE0LG_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_---0LB_0RA0RF_0LE0RG_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19781_13 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_---0RB_0LA0LF_1RB0LG_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_---0LB_0RA0RF_1LB0RG_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19781_14 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_---0RB_0LA0LF_1RB0LG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_---0LB_0RA0RF_1LB0RG_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
