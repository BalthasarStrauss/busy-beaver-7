(* SBC7_2147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2147_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RG_1RB0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LG_1LB0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2147_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RG_1RB0RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LG_1LB0LF_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2147_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB0RG_1RB0RG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB0LG_1LB0LG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2147_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1LB_0RG0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1RB_0LG0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2147_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RD_1RB0RF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LD_1LB0LF_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2147_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RD_1RB0RF_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LD_1LB0LF_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2147_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RD_1RB0RF_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LD_1LB0LF_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2147_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RD_1RB0RF_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LD_1LB0LF_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2147_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RG_1RB0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LG_1LB0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2147_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RG_1RB0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LG_1LB0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2147_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RG_1RB0RF_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LG_1LB0LF_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2147_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0LG_1LB1RG_1RB0RF_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0RG_1RB1LG_1LB0LF_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2147_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0RE_0LF0LA_1RE0RG_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0LE_0RF0RA_1LE0LG_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2147_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LE_0LB0LE_0RG0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RE_0RB0RE_0LG0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2147_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LF_0LB0LE_0RG0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RF_0RB0RE_0LG0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
