(* SBC7_19818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19818_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_0LF0LA_0RE0LC_0RA---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19818_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_0LF0LA_0RE0LC_0RA---_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19818_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_0LF0LA_0RE0LC_0RG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19818_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_0LF0LA_1LD1RD_0RB---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19818_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1LF0LA_0RE0LC_1RE---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19818_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1LF0LA_0RE0LC_1RG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19818_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1RB0LA_0RE0LF_1LD---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19818_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RG_1RB0LA_0RE0LF_1LD---_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19818_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0RG0LA_0LF0LG_0LD---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_0LG0RA_0RF0RG_0RD---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19818_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0RG0LA_0LF0LG_0LD---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_0LG0RA_0RF0RG_0RD---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19818_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0RG0LA_0LF0LG_0RB---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_0LG0RA_0RF0RG_0LB---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19818_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_0RG0LA_1LF0LG_0RE---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_0LG0RA_1RF0RG_0LE---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19818_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19818_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19818_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1LA0LD_0LD0LD_---0RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
