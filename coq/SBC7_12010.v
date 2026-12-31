(* SBC7_12010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_12010_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0LE---_1LF1LE_0LB1LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0RE---_1RF1RE_0RB1RG_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_12010_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0LE---_1LF1LE_0LB1LG_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0RE---_1RF1RE_0RB1RG_1LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_12010_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0LE---_1LF1LE_0LB1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0RE---_1RF1RE_0RB1RG_1LG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_0LB0LB_0LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_0RB0RB_0RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_0LB0LB_0LB1LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_0RB0RB_0RB1RG_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_0LB0LB_0LF1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_0RB0RB_0RF1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_0LB0LG_0LB1LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_0RB0RG_0RB1RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_0RF0LB_0LB1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_0LF0RB_0RB1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12010_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_1LF0RF_0LB0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_1RF0LF_0RB0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_12010_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE---_1RA0LG_0LB1LE_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE---_1LA0RG_0RB1RE_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE0LD_0LB0LG_0LB1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE0RD_0RB0RG_0RB1RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE0LG_0LB0LB_0LB1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE0RG_0RB0RB_0RB1RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE0LG_1RB0LB_1LB1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE0RG_1LB0RB_1RB1RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12010_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE0RG_1LF0RF_0LB0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE0LG_1RF0LF_0RB0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12010_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1LF_0RD0LB_0LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE1RF_0LD0RB_0RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
