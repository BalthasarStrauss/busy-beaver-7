(* SBC7_17315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_17315_00 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RB1LD_1LE---_1LF0LE_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LG_1LB1RD_1RE---_1RF0RE_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17315_01 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_0LC1RB_1RF0RA_1RB---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17315_02 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB---_1RD1LF_1RA1LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17315_03 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB---_1RF1LE_1LB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17315_04 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB1LF_1RD1LE_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17315_05 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB1RF_1RD1LE_---0RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17315_06 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RE0LD_1LB1RF_1RD1LE_---1LA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17315_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17315_08 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LD1LD_1LE0LC_1LF0RA_1RE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0RD1RD_1RE0RC_1RF0LA_1LE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17315_09 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LF0RD_---0LE_0LC0RA_1RG1LB_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0RF0LD_---0RE_0RC0LA_1LG1RB_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17315_10 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LF0RD_---0LE_0LC0RF_1RG1LB_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0RF0LD_---0RE_0RC0LF_1LG1RB_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17315_11 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_0LF0LG_0LB1RD_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_0RF0RG_0RB1LD_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17315_12 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_0LF0LG_0RB1RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_0RF0RG_0LB1LD_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17315_13 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1LF0LG_0RE0LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1RF0RG_0LE0RF_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17315_14 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RA0LD_1LE---_1RE0LF_0LB1RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LA0RD_1RE---_1LE0RF_0RB1LD_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.
