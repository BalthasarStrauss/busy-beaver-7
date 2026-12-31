(* SBC7_13137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0RE_0LF0LA_0LB0RE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0LE_0RF0RA_0RB0LE_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0RE_0LF0LA_0LB1RC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0LE_0RF0RA_0RB1LC_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0LF0LA_0LB0LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0RF0RA_0RB0RB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_03 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0LF0LA_0LD0LD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0RF0RA_0RD0RD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_04 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0LF0LA_1RE0LD_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0RF0RA_1LE0RD_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_05 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RF_0LF0LA_0LB0LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LF_0RF0RA_0RB0RB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_06 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RF_0LF0LA_0LB0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LF_0RF0RA_0RB0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_07 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1RC1LB_0LF0LA_0LB0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1LC1RB_0RF0RA_0RB0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13137_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_0RB0LE_0LF1LG_0RG1LC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_0LB0RE_0RF1RG_0LG1RC_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13137_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RB_0RB0LF_0LF0RE_1LG1LC_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LB_0LB0RF_0RF0LE_1RG1RC_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13137_10 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_0LB1LF_1LD1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_0RB1RF_1RD1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13137_11 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RD_1LE0RF_1RC0LB_1RG0LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13137_12 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RG_1LE0LB_0RE1LF_0LG0LA_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LG_1RE0RB_0LE1RF_0RG0RA_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010111 d1=010110 d1a=- *)
Lemma sbc7_13137_13 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LB_1RE1RB_1LB1LG_1LG1RC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0RB_1LE1LB_1RB1RG_1RG1LC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;0;0] [1] [0;1;0;1;1;1] [0;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13137_14 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
