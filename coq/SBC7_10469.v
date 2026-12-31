(* SBC7_10469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_00 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LA_0LE0RA_0LG1LF_0LB---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RA_0RE0LA_0RG1RF_0RB---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_01 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_02 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_03 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_04 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_05 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10469_06 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_07 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_0LG1LF_0LB---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_0RG1RF_0RB---_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_08 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_09 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_10 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_11 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_12 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10469_13 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE0RA_1RB1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10469_14 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RB_0LE1RE_1LG1LF_0LB---_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LB_0RE1LE_1RG1RF_0RB---_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
