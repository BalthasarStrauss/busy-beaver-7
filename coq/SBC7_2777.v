(* SBC7_2777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2777_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF0LD_0LE0LE_1LC0RB_0RA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2777_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF0LD_0LE0LE_1LC0RB_1RA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2777_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF0LD_0LE0LE_1LC0RE_0RA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2777_03 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF0LD_0LE0LE_1LC0RE_1RA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2777_04 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF0LD_0RE0RB_0LB---_0LD0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LF_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RF_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LF_0LB0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RF_0RB0LG_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LF_0LB0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RF_0RB0LG_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LF_0LB0RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RF_0RB0LG_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LF_0LB1RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RF_0RB1LF_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_2777_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LF_1LB0RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RF_1RB0LG_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_2777_11 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LG_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RG_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_2777_12 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LG_0LB0RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RG_0RB0LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF0LG_0LB1RF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF0RG_0RB1LF_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2777_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RF1LD_1LE---_0LF1RB_0LB0RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LF1RD_1RE---_0RF1LB_0RB0LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
