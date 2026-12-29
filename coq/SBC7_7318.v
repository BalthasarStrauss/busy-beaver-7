(* SBC7_7318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_00 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RC_0RA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LC_0LA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_01 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RF_0RA0LG_0LE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LF_0LA0RG_0RE0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_02 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RF_0RA0LG_0LE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LF_0LA0RG_0RE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_03 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RF_0RA0LG_0LE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LF_0LA0RG_0RE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_04 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RF_0RA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LF_0LA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_05 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RF_0RA0LG_1RB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LF_0LA0RG_1LB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_06 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE0RF_0RA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE0LF_0LA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_07 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE1LB_0RA0LG_0LE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE1RB_0LA0RG_0RE0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_08 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE1LB_0RA0LG_0LE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE1RB_0LA0RG_0RE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_09 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE1LB_0RA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE1RB_0LA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_10 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE1LB_0RA0LG_1RB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE1RB_0LA0RG_1LB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7318_11 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE1LB_0RA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE1RB_0LA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_7318_12 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RF0LD_0LE---_1LA0RF_0RG0LF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LF0RD_0RE---_1RA0LF_0LG0RF_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_7318_13 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RF0LD_0LE---_1LA1LA_0RG0LF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LF0RD_0RE---_1RA1RA_0LG0RF_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_7318_14 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RF0LD_0LE---_1LA1LG_0RG0LF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LF0RD_0RE---_1RA1RG_0LG0RF_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.
