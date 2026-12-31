(* SBC7_15381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15381_00 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD0RD_0LE1RG_1RF0LB_0RC---_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD0LD_0RE1LG_1LF0RB_0LC---_0LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15381_01 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD1LA_1RE0RG_1LB1RF_0RD1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD1RA_1LE0LG_1RB1LF_0LD1RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15381_02 : ~halts (TM_from_str "1RB1LC_0LA0LC_0RD---_1LG0RE_0LF0RB_1RC1LD_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_0LD---_1RG0LE_0RF0LB_1LC1RD_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15381_03 : ~halts (TM_from_str "1RB1LC_0LA0LC_0RD0LE_1LE0RE_0LF0LG_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_0LD0RE_1RE0LE_0RF0RG_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15381_04 : ~halts (TM_from_str "1RB1LC_0LA0LC_0RD0LG_1LE0RE_0LF1RB_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_0LD0RG_1RE0LE_0RF1LB_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15381_05 : ~halts (TM_from_str "1RB1LC_0LA0LC_0RD1LG_0RG1RE_0RF1RG_1RC---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_0LD1RG_0LG1LE_0LF1LG_1LC---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15381_06 : ~halts (TM_from_str "1RB1LC_0LA0LC_1LD1LB_0RE---_0LE1RF_1RG0RD_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_1RD1RB_0LE---_0RE1LF_1LG0LD_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15381_07 : ~halts (TM_from_str "1RB1LC_0LA0LC_1LD1LB_0RE---_0RC1RF_1RG0RD_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RC_1RD1RB_0LE---_0LC1LF_1LG0LD_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15381_08 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE0LG_1RF1LB_0RC0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE0RG_1LF1RB_0LC0LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15381_09 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE0LG_1RF1RB_0RC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE0RG_1LF1LB_0LC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15381_10 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE1RG_1LF1LB_0RD---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE1LG_1RF1RB_0LD---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15381_11 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD0RD_0LE1RG_1LF1LB_1RA---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD0LD_0RE1LG_1RF1RB_1LA---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15381_12 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0LB_1RF0RE_0RD0LG_1LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15381_13 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0LB_1RF0RE_0RD0LG_1LC0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15381_14 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD0LB_1RF0RE_0RD0RG_1LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
