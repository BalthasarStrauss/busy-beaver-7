(* SBC7_15524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15524_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0RF_0LA1LF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0LF_0RA1RF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15524_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0RG_0LA1LF_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0LG_0RA1RF_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_15524_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1LF_1LE1RB_0LF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1RF_1RE1LB_0RF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_15524_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1LF_1LE1RB_0LG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1RF_1RE1LB_0RG---_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_15524_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1LF_1LE1RB_1RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1RF_1RE1LB_1LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15524_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1RB_0LA1LF_0LG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1LB_0RA1RF_0RG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15524_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA1RF_0LA1LF_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA1LF_0RA1RF_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15524_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_0RE0LE_0LA1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_0LE0RE_0RA1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15524_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_0RE0LF_0LA1LE_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_0LE0RF_0RA1RE_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15524_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_0RE0LF_0LA1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_0LE0RF_0RA1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_15524_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_1RE1LG_1LC1LF_1LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_1LE1RG_1RC1RF_1RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15524_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_1RE1LG_1LD1LF_1LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_1LE1RG_1RD1RF_1RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_15524_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_1RE1LG_1LE1LF_1LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_1LE1RG_1RE1RF_1RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_15524_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RF_1RE1LG_1LG1LF_1LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LF_1LE1RG_1RG1RF_1RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15524_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1LF_1LE0LD_0LA0LA_0RG---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1RF_1RE0RD_0RA0RA_0LG---_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.
