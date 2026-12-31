(* SBC7_14473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14473_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LA_1LE0LD_1RA0LF_0LB0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0RA_1RE0RD_1LA0RF_0RB0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14473_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RC_1LE---_1LF0LB_0LA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0LC_1RE---_1RF0RB_0RA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14473_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0RC_1LE---_1LF0LD_0LA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0LC_1RE---_1RF0RD_0RA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14473_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD1LF_1LE---_1LF0LB_0LA0LC_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD1RF_1RE---_1RF0RB_0RA0RC_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14473_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD1LF_1LE---_1LF0LD_0LA0LC_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD1RF_1RE---_1RF0RD_0RA0RC_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14473_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LG_1RE0LC_1LA0RF_1RC---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14473_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LG_1RE0LC_1LA0RF_1RC---_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14473_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RE_1LE---_1RA0LF_0LB0LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14473_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RF_0LE0RA_1LG1RB_0LD---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14473_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LD_1LE---_0LF0LF_1RA0LB_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14473_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RC_1LE1RE_1RB0LF_1RA1LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14473_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14473_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14473_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_1LE---_1RA0LF_0LB0LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14473_14 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_1LE---_1RA0LF_0LB0RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
