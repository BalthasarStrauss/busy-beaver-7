(* SBC7_17754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_0RA0RF_1RE0RC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_0LA0LF_1LE0LC_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17754_01 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1RC_0RA1RE_1LF1RG_0LB0LE_1LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1LC_0LA1LE_1RF1LG_0RB0RE_1RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_02 : ~halts (TM_from_str "1RB---_1LC0RA_0RG0LD_1LE1LE_0LF0LE_1RC0LD_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG0RD_1RE1RE_0RF0RE_1LC0RD_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17754_03 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LG0LE_1LD1RF_1LF0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RG0RE_1RD1LF_1RF0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_04 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE1LE_0LC0LE_0RG0LG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE1RE_0RC0RE_0LG0RG_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=001110 d1a=- *)
Lemma sbc7_17754_05 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1RD_0RF0LE_0LB0LC_1LD0RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1RF1LD_0LF0RE_0RB0RC_1RD0LG_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_06 : ~halts (TM_from_str "1RB---_1LC0RC_0LF0RD_0RG0LE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RF0LD_0LG0RE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_07 : ~halts (TM_from_str "1RB---_1LC0RC_0LG0RD_0LA0RE_0LF0LD_0RB0LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RG0LD_0RA0LE_0RF0RD_0LB0RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17754_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LC1LA_1LF1RE_1RB1LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RC1RA_1RF1LE_1LB1RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17754_09 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1RB_1RC1LF_1LD0LE_0LG0LC_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RE1LB_1LC1RF_1RD0RE_0RG0RC_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17754_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_1LE1RG_0LF0LB_1RD1RD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF0RD_1RE1LG_0RF0RB_1LD1LD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RA0LD_0LC1LE_0LF1LG_1LG0LG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LA0RD_0RC1RE_0RF1RG_1RG0RG_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17754_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_0RA1LE_0LG0RF_1LA1LF_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_0LA1RE_0RG0LF_1RA1RF_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17754_13 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_0LC0LF_1RA0LA_1LG0RE_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LE0RD_0RC0RF_1LA0RA_1RG0LE_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17754_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RA_0LE0RB_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LA_0RE0LB_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
