(* SBC7_2495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RG1LA_1LE0RF_1LA1LG_1RB1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0LG1RA_1RE0LF_1RA1RG_1LB1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_01 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RG1LA_1LE1RF_1LA0LG_0LF0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_0LG1RA_1RE1LF_1RA0RG_0RF0LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2495_02 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1LC1RE_0LE0RF_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1RC1LE_0RE0LF_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2495_03 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1LC1RE_0LE0RF_0RG---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1RC1LE_0RE0LF_0LG---_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2495_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_0RF---_1LB1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_0LF---_1RB1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2495_05 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_0RF---_1LB1RG_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_0LF---_1RB1LG_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2495_06 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_0RF---_1LG1RF_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_0LF---_1RG1LF_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_2495_07 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0LC_1RE0LB_0RF---_1LG1RF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0RC_1LE0RB_0LF---_1RG1LF_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2495_08 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_0RE0LE_1LB1RF_1RB1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_09 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1LE0RF_1LA0LF_1RB1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0LB_1RE0LF_1RA0RF_1LB1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2495_10 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1LE1RF_1LA0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0LB_1RE1LF_1RA0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_11 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1LE1RF_1LA0LG_0LF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0LB_1RE1LF_1RA0RG_0RF0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1LE1RF_1LA0LG_0LF0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0LB_1RE1LF_1RA0RG_0RF0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1LE1RF_1LA0LG_0LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0LB_1RE1LF_1RA0RG_0RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_2495_14 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LA0RB_1LE1RF_1LA0LG_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1RA0LB_1RE1LF_1RA0RG_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
