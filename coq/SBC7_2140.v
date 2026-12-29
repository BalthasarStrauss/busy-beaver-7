(* SBC7_2140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=111100 d1a=1 *)
Lemma sbc7_2140_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE0LG_1LB0LE_0RA0RD_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE0RG_1RB0RE_0LA0LD_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE0RG_1LB0LE_0RA0RD_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE0LG_1RB0RE_0LA0LD_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE0RG_1LB0LE_0RA0RD_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE0LG_1RB0RE_0LA0LD_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RG_1LB0LE_0RA0RD_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1LG_1RB0RE_0LA0LD_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RG_1LB0LE_0RA0RD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1LG_1RB0RE_0LA0LD_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RG_1LB0LE_0RA0RD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1LG_1RB0RE_0LA0LD_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RG_1LB0LE_0RA0RD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1LG_1RB0RE_0LA0LD_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RG_1LB0LE_0RA0RD_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1LG_1RB0RE_0LA0LD_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_2140_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_1LE1RG_1LB0LE_0RA0RD_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD---_1RE1LG_1RB0RE_0LA0LD_1RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2140_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_1RE1LD_0RA1RG_1RA---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2140_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0RE0LB_1LB1RF_1LD0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RG_0LE0RB_1RB1LF_1RD0LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2140_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0RE0RF_1LB1LE_1LC1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RG_0LE0LF_1RB1RE_1RC1LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2140_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0RE0RF_1LB1LE_1LC1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RG_0LE0LF_1RB1RE_1RC1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2140_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0RE0RF_1LB1LE_1LC1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RG_0LE0LF_1RB1RE_1RC1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2140_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1RE0LB_1RC---_1RG0RE_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_1LE0RB_1LC---_1LG0LE_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
