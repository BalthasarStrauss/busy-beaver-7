(* SBC7_3912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3912_00 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RF_1LE---_0LA0LD_1LD0RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LF_1RE---_0RA0RD_1RD0LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_3912_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD0RF_1LE---_0LA0LD_1LD0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD0LF_1RE---_0RA0RD_1RD0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001001 d1=011001 d1a=01 *)
Lemma sbc7_3912_02 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1LG_1LE---_1RB1LC_0LA1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0;0;1] [0;1;1;0;0;1] [1;1;1;1;1;1] [0;1] [0;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3912_03 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RC_1LE0RE_1RA0LC_0RG1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3912_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RE_0LE1RF_1RF1LD_0RA0LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3912_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RG_1LE---_1LA0RA_0LD0RA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LG_1RE---_1RA0LA_0RD0LA_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3912_06 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RG_1LE---_1LA0RA_0LD0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LG_1RE---_1RA0LA_0RD0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3912_07 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RG_1LE---_1LA0RA_0LD1RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LG_1RE---_1RA0LA_0RD1LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3912_08 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_0LE0RA_1RB1LF_1LG1RG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_0RE0LA_1LB1RF_1RG1LG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3912_09 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE0LG_1RB0LF_1LD0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE0RG_1LB0RF_1RD0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3912_10 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE0LG_1RB0LF_1LD0RA_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE0RG_1LB0RF_1RD0LA_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3912_11 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE0LG_1RB0LF_1LD0RE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE0RG_1LB0RF_1RD0LE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3912_12 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE0LG_1RB0LF_1LD0RE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE0RG_1LB0RF_1RD0LE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3912_13 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE0RF_1LA0LE_1LE0RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE0LF_1RA0RE_1RE0LG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3912_14 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_1LE0RF_1LA0LE_1LE1RG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_1RE0LF_1RA0RE_1RE1LG_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
