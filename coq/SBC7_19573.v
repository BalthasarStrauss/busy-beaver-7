(* SBC7_19573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19573_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0LD_0LE0RA_1LA0LE_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0RD_0RE0LA_1RA0RE_0LG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19573_01 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0LD_0LE1RG_1LA1LE_1RG1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0RD_0RE1LG_1RA1RE_1LG1LB_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19573_02 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD1LC_0LE0RA_1LA0LE_0RG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD1RC_0RE0LA_1RA0RE_0LG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19573_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD---_0LE0LF_1LA1RF_0RD0RA_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19573_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD0RE_1LE0RC_0LA0LF_0RA---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD0LE_1RE0LC_0RA0RF_0LA---_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19573_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RE_0LA1LB_0RB1RF_1RA---_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19573_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RE_0LA1LB_0RB1RF_1RA---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19573_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RF_1LE1RE_0LA0LA_1LD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19573_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19573_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD---_1RA0LE_1LA1RF_0RD0RA_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_19573_10 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1LE_1RC0LC_---1LF_0LG0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD1RE_1LC0RC_---1RF_0RG0RD_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19573_11 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA0LB_0RF1RB_0LC0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19573_12 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA0LB_0RF1RB_0LC0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19573_13 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA0LB_0RF1RB_0LG0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19573_14 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA0LE_1RF0LB_1RC0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
