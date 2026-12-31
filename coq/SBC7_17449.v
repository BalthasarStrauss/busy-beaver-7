(* SBC7_17449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17449_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0RC_1LF0LA_0RG0LB_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0LC_1RF0RA_0LG0RB_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17449_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LE_1LF0LA_0RG0LD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RE_1RF0RA_0LG0RD_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17449_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LE_1LF0LG_0RG0LD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RE_1RF0RG_0LG0RD_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17449_03 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LG_0LF0LA_0RA0LD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RG_0RF0RA_0LA0RD_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17449_04 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1RC1LB_0LF0LA_0LG0LB_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1LC1RB_0RF0RA_0RG0RB_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17449_05 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1RC1LB_1LF0LA_0RG0LB_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1LC1RB_1RF0RA_0LG0RB_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17449_06 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB---_0RF0LA_0LG1LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB---_0LF0RA_0RG1RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17449_07 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1LE_0RF0LA_0LG1LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1RE_0LF0RA_0RG1RF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17449_08 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RD_1LE1RB_1LA1LF_0LG0RG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LD_1RE1LB_1RA1RF_0RG0LG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17449_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LB1RD_1LB1RB_0LB1LF_0LG0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RB1LD_1RB1LB_0RB1RF_0RG0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17449_10 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RD_1RB0LF_1LF1RE_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LD_1LB0RF_1RF1LE_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17449_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LA_0RE0RC_0LF0LG_1LB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RA_0LE0LC_0RF0RG_1RB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17449_12 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB1LF_1LD1RD_0LG0LA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LF_1RB1RF_1RD1LD_0RG0RA_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17449_13 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LG0LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RG0RA_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17449_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RF_1LB1RG_0LF0LA_0RC1LD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LF_1RB1LG_0RF0RA_0LC1RD_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
