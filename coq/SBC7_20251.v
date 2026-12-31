(* SBC7_20251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20251_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LB_---0RA_1RF0LB_0RG0RE_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20251_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE1LD_1RC0LB_0LE0RA_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20251_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE1LD_1RD1LE_1RG0LB_0RE---_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D E G [1] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20251_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20251_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA0LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20251_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA1LE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20251_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RG0LD_1LE1LC_1RB1RC_0RA1LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20251_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1RE1LF_1LD---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1LE1RF_1RD---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20251_08 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0LD_0LE---_1RD1LC_1RF0RB_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20251_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0RD_---0LE_1LF0RC_0RA0LB_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20251_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF0RD_---0LE_1LF0RC_0RA0LB_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20251_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20251_12 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20251_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20251_14 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
