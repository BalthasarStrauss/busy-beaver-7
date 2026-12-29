(* SBC7_3303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3303_00 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC0LF_0RC---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3303_01 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC0LF_0RC---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3303_02 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC0LF_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3303_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC1LD_0RC---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3303_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC1LD_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3303_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC1RD_0RC---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3303_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0LA0RB_1RC1RD_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3303_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0RE---_0RC1LF_0LA0RD_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3303_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_0RE---_0RC1LF_0LA0RD_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_3303_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD---_1LA1RF_0RD0RA_0LA1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD---_1RA1LF_0LD0LA_0RA1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_3303_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD---_1LA1RF_0RD0RA_0LA1RG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD---_1RA1LF_0LD0LA_0RA1LG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_3303_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD---_1RE0LA_1LF0RD_1RE1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD---_1LE0RA_1RF0LD_1LE1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_3303_12 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD---_1RE0LA_1LF0RD_1RE1LG_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD---_1LE0RA_1RF0LD_1LE1RG_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_3303_13 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LD_1LA0RF_1LA---_1RG1LC_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3303_14 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LF_1LA0RD_1LC1RG_1LE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RF_1RA0LD_1RC1LG_1RE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
