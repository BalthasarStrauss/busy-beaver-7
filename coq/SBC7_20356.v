(* SBC7_20356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20356_00 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RE0LD_1LA1LG_1RF0RB_1LC1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20356_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RE0LD_1LA1LG_1RF0RB_1LG1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_02 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_0LE0LE_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_0RE0RE_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_03 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_0LE0RC_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_0RE0LC_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_04 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_0LE0RC_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_0RE0LC_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_05 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_0LE0RF_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_0RE0LF_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_06 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_0LE0RF_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_0RE0LF_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_07 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_1RC0LE_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_1LC0RE_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20356_08 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_1RC0LE_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_1LC0RE_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20356_09 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LA0LD_1RE0RE_1LB---_1LB1RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20356_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LA0LD_1RE0RF_0LB---_1LB1RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20356_11 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LA0LD_1RE0RF_1LB---_1LB1RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20356_12 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RA1LD_0LE0RB_1LB---_0LA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20356_13 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RA1LD_0LE0RB_1LB---_0RD1LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20356_14 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LF1LD_0LE0RA_1LB---_0RD0RE_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
