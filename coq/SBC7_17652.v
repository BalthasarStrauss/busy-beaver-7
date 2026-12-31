(* SBC7_17652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17652_00 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD0RF_0LE0RF_0RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD0LF_0RE0LF_0LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17652_01 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD---_1LE1RF_1LA1LE_1LF0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD---_1RE1LF_1RA1RE_1RF0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_17652_02 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD---_1LE1RG_1LF0RA_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD---_1RE1LG_1RF0LA_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17652_03 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LC0LA_1LE1RC_1LA0RF_1RB1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RC0RA_1RE1LC_1RA0LF_1LB1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_17652_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LE1RB_1LF1LE_1RD1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RE1LB_1RF1RE_1LD1RA_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [1] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17652_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_0LE1RC_1LA1LF_0RG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_0RE1LC_1RA1RF_0LG---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17652_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_0LE1RC_1LA1LG_0RA---_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_0RE1LC_1RA1RG_0LA---_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17652_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LA1LF_0RG0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RA1RF_0LG0LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17652_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LF_0LE0LG_1LA1LE_0RA1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RF_0RE0RG_1RA1RE_0LA1RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17652_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RD_0LE1RB_1LF1LC_0RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LD_0RE1LB_1RF1RC_0LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17652_10 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_0LE0LG_1LA1LE_0RA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_0RE0RG_1RA1RE_0LA0RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17652_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1LE_1LA0LE_0RG0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE1RE_1RA0RE_0LG0LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17652_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1LE_1LA0LE_1RG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE1RE_1RA0RE_1LG0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17652_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1LE_1LA0LE_1RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LB_1RE1RE_1RA0RE_1LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17652_14 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0RF_0LE0RA_1LA0RF_1LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD0LF_0RE0LA_1RA0LF_1RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
