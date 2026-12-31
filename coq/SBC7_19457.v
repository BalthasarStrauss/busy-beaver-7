(* SBC7_19457.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19457) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0LE_0RA0LF_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0RE_0LA0RF_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0LE_0RA0LG_0LC1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0RE_0LA0RG_0RC1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0LE_0RA0LG_0LE1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0RE_0LA0RG_0RE1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_03 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0LE_0RA0LG_1RC0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0RE_0LA0RG_1LC0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_04 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0LE_0RF---_1RB1LG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0RE_0LF---_1LB1RG_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_05 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0RE_0LA1LA_---1LG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0LE_0RA1RA_---1RG_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_06 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA0RE_0LA1LA_0LG1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA0LE_0RA1RA_0RG1RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_07 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1LE_0RE1RB_---1LG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1RE_0LE1LB_---1RG_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RD_0LA1LE_0RE1RB_0LG1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LD_0RA1RE_0LE1LB_0RG1RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19457_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0LG_1LA0RD_1LC1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0RG_1RA0LD_1RC1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_19457_10 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0LG_1LA0RD_1LD1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0RG_1RA0LD_1RD1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_19457_11 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0LG_1LA0RD_1LD1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0RG_1RA0LD_1RD1RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19457_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0RG_1LA0RD_0LD0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0LG_1RA0LD_0RD0LD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19457_13 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA0RG_1LA0RD_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA0LG_1RA0LD_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19457_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD0RE_0LA1LA_0LA0RD_---0LG_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD0LE_0RA1RA_0RA0LD_---0RG_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
