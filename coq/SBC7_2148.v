(* SBC7_2148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_2148_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LG_0LB0RD_1RD0RA_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RG_0RB0LD_1LD0LA_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_2148_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LG_0LB1LC_1RD0RA_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RG_0RB1RC_1LD0LA_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2148_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LG_1LB0LG_1RB0RF_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RG_1RB0RG_1LB0LF_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2148_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LG_1LB0RD_1RB0RF_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RG_1RB0LD_1LB0LF_1LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2148_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1LG_1LB1RG_1RB0RF_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1RG_1RB1LG_1LB0LF_1LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2148_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1RF_0LB0LE_0RG0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1LF_0RB0RE_0LG0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2148_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1RG_0LB0LE_0RG0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1LG_0RB0RE_0LG0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101101 d1=111101 d1a=- *)
Lemma sbc7_2148_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE1RG_1LB0LE_0RG0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE1LG_1RB0RE_0LG0LD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2148_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1RD0LE_0LB1RC_0RG0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1LD0RE_0RB1LC_0LG0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2148_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1RD0LE_0LB1RC_0RG0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1LD0RE_0RB1LC_0LG0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2148_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1LE0LG_1LB1RC_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1RE0RG_1RB1LC_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2148_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1LE0LG_1LB1RC_1RB0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1RE0RG_1RB1LC_1LB0LF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2148_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1LE1LG_1LB0RB_1RB0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1RE1RG_1RB0LB_1LB0LF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2148_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1LE1LG_1LB0RD_1RB0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1RE1RG_1RB0LD_1LB0LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2148_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LA_1LE1LG_1LB0RF_1RB0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RA_1RE1RG_1RB0LF_1LB0LF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
