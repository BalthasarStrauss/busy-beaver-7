(* SBC7_19453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19453_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1LE_0LA1RF_0RB---_0RC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1RE_0RA1LF_0LB---_0LC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19453_01 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1LE_0LA1RF_0RB---_0RC0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1RE_0RA1LF_0LB---_0LC0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19453_02 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1LE_0LA1RF_0RB0LG_0RC0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1RE_0RA1LF_0LB0RG_0LC0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19453_03 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1LE_0LA1RF_0RB0LG_0RC1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1RE_0RA1LF_0LB0RG_0LC1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19453_04 : ~halts (TM_from_str "1RB1LC_0RC0RD_1RD0LF_1RE1RG_1RF0RE_1LD1RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19453_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LB_1LA1RF_1RD1RG_0RC0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19453_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LC_1LA0LF_1RD---_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19453_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB1LE_1LG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RE_1RG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19453_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB1LE_1LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RE_1RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19453_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB1LE_1LG---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RE_1RG---_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19453_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB1LE_1LG---_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RE_1RG---_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19453_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LB_1RB1LF_1RB---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RB_1LB1RF_1LB---_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19453_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1RE0LB_0LF1LD_0RA1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1LE0RB_0RF1RD_0LA1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19453_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RA_1LA1RB_0RF0RG_1LE1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19453_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0RA_1LA1RB_0RF0RG_1LG1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.
