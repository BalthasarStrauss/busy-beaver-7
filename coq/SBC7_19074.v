(* SBC7_19074.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19074) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19074_00 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LD_0LE1LD_1RE1RA_1RG0RG_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19074_01 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LD_0LE1LD_1RE1RA_1RG0RG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19074_02 : ~halts (TM_from_str "1RB0RF_0LC0LD_---1LD_0LE1LD_1RF1RA_1RG0RG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19074_03 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RD0RB_1RE0LF_1LD0RA_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_0LD0LB_1LE0RF_1RD0LA_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19074_04 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RD0RD_1RE0LF_1LD0RA_0LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_0LD0LD_1LE0RF_1RD0LA_0RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19074_05 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RD0RD_1RE0LF_1LD0RA_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_0LD0LD_1LE0RF_1RD0LA_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19074_06 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RD0RD_1RE0LF_1LD0RA_0LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_0LD0LD_1LE0RF_1RD0LA_0RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19074_07 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RE0RD_1RE0LF_1LD0RA_0LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_0LE0LD_1LE0RF_1RD0LA_0RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19074_08 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RB0RD_1RE0LF_1LD0RA_0LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_1LB0LD_1LE0RF_1RD0LA_0RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19074_09 : ~halts (TM_from_str "1RB0RF_0LC0LE_1LG1LD_0RB---_1LA1RF_0RG0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RE_1RG1RD_0LB---_1RA1LF_0LG0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19074_10 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19074_11 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LA0RD_0RE---_1LC1LG_0RC0LG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19074_12 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RE1LD_1LB1LG_0RA---_0LC1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_1LE1RD_1RB1RG_0LA---_0RC1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19074_13 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RG1LD_1LE1LG_1LA0LF_0LC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_1LG1RD_1RE1RG_1RA0RF_0RC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19074_14 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RG1LD_1LE1LG_1LA1RF_0LC1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_1LG1RD_1RE1RG_1RA1LF_0RC1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
