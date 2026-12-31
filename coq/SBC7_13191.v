(* SBC7_13191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13191_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LB_1LD0LA_0RE0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RB_1RD0RA_0LE0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13191_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LG_0LF1RG_0RA0LB_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RG_0RF1LG_0LA0RB_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13191_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0RC_1LF0LA_0RG0LB_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0LC_1RF0RA_0LG0RB_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13191_03 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LG_0LF0LA_0RA0LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RG_0RF0RA_0LA0RD_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13191_04 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1RA_0LF0LC_0RA0LG_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1LA_0RF0RC_0LA0RG_1RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13191_05 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB---_0LF0LA_1RE0LB_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB---_0RF0RA_1LE0RB_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13191_06 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RF_0LF0LA_0RA0LB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LF_0RF0RA_0LA0RB_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13191_07 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1RC1LB_0RF0LA_0LG1LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1LC1RB_0LF0RA_0RG1RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13191_08 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LE_1LE1LA_0LF0RE_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RE_1RE1RA_0RF0LE_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13191_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LB1RD_1LB1RB_0LB1LF_0LG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RB1LD_1RB1LB_0RB1RF_0RG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13191_10 : ~halts (TM_from_str "1RB---_0RC1LE_1LB1RD_1LB1RB_0LB1LF_0LG0LA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RB1LD_1RB1LB_0RB1RF_0RG0RA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13191_11 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RD_0RB0LA_1LF0RD_0LA1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LD_0LB0RA_1RF0LD_0RA1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13191_12 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0LE1RE_0LG0RF_0LE0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13191_13 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_1LB1RF_0LF0LA_0RG0LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LG_1RB1LF_0RF0RA_0LG0RB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13191_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1LB1RB_0LB1LG_0RC1RE_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1RB1LB_0RB1RG_0LC1LE_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
