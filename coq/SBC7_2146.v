(* SBC7_2146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2146_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE0RG_0LB1RC_0RG0LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_0RE0LG_0RB1LC_0LG0RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2146_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE1RB_0LB0RC_0RG0LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_0RE1LB_0RB0LC_0LG0RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2146_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0LE1RF_0LB0RC_0RG0LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_0RE1LF_0RB0LC_0LG0RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_2146_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LB_1RF0RG_0RG0LD_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RB_1LF0LG_0LG0RD_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2146_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LC_0LF0LA_1RE0RG_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RC_0RF0RA_1LE0LG_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2146_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB0RE_0LG1LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB0LE_0RG1RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2146_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB0RE_0LG1LD_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB0LE_0RG1RD_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2146_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB0RE_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB0LE_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2146_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LF_0LB1RB_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RF_0RB1LB_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2146_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_0LB0RG_1RB1LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_0RB0LG_1LB1RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2146_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RB_0RG0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LB_0LG0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2146_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RB_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LB_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2146_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RF_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LF_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2146_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RG_1RB0RF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LG_1LB0LF_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2146_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RG_1RB0RF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LG_1LB0LF_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
