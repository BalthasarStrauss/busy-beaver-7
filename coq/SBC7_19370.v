(* SBC7_19370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19370_00 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LD1RE_0LA0LG_1RF0LD_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19370_01 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD0LD_1LA1RE_0RF0RC_0RG0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19370_02 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD1RE_1LA1RF_0RG0LB_---0RA_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19370_03 : ~halts (TM_from_str "1RB1LB_0RC1LE_0LD1LC_1RE0LG_0RF---_1LG0RC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_0RD1RC_1LE0RG_0LF---_1RG0LC_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19370_04 : ~halts (TM_from_str "1RB1LB_0RC1LE_0LD1LC_1RE0LG_0RF---_1LG0RC_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_0RD1RC_1LE0RG_0LF---_1RG0LC_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19370_05 : ~halts (TM_from_str "1RB1LB_0RC1LE_0RD0LA_1LD1LE_0LF0LG_0RB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RE_0LD0RA_1RD1RE_0RF0RG_0LB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19370_06 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD1RA_0LA0LB_0RE1RF_1RG0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19370_07 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD1RF_0LB1RG_0LF---_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19370_08 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_0LE0LA_1RF0RD_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_0RE0RA_1LF0LD_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19370_09 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD1LC_0LE0LA_1RF1RF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD1RC_0RE0RA_1LF1LF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19370_10 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD1LC_1LE0LA_1LF1RA_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD1RC_1RE0RA_1RF1LA_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19370_11 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD1LC_1LE0LA_1RA1LF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD1RC_1RE0RA_1LA1RF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19370_12 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD1LC_1LE0LA_1RA1RA_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD1RC_1RE0RA_1LA1LA_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19370_13 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0LE_0LE1RB_0RA1LA_---0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0RE_0RE1LB_0LA1RA_---0RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19370_14 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0LE_0LE1RB_0RA1LA_---0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0RE_0RE1LB_0LA1RA_---0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
