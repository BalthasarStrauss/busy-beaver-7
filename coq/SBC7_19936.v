(* SBC7_19936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_00 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1RD_0RE0LF_1LF0RF_0LA0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RE1LD_0LE0RF_1RF0LF_0RA0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_01 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1RD_0RE0LF_1LF0RF_0LA1LD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RE1LD_0LE0RF_1RF0LF_0RA1RD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_02 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1RD_0RE0LF_1LF1RD_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RE1LD_0LE0RF_1RF1LD_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_03 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1LD_1RE0LA_1RF0RE_1RA1RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19936_04 : ~halts (TM_from_str "1RB1LG_0LC0LB_1LE1LD_1LB1RE_0RD1LF_0LA1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RB_1RE1RD_1RB1LE_0LD1RF_0RA1LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19936_05 : ~halts (TM_from_str "1RB1LG_0LC0LC_0LA1RD_0RE0LB_0LF0RC_0RG---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RC_0RA1LD_0LE0RB_0RF0LC_0LG---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19936_06 : ~halts (TM_from_str "1RB1LG_0LC0LC_0LA1RD_0RE0LB_1LF0RC_0RG---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RC_0RA1LD_0LE0RB_1RF0LC_0LG---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19936_07 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LA_1RA0RE_1RF1LB_0RD0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RA_1LA0LE_1LF1RB_0LD0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_08 : ~halts (TM_from_str "1RB1LG_0LC0LD_1LF0RD_1LA1RE_0RC0LF_0LA---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RD_1RF0LD_1RA1LE_0LC0RF_0RA---_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19936_09 : ~halts (TM_from_str "1RB1LG_0LC0LD_1RF1LA_0RB0RE_1LB1RF_0RA---_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D A [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_10 : ~halts (TM_from_str "1RB1LG_0LC0LF_---1RD_0RE0LB_1LF0RF_0LA1RD_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_---1LD_0LE0RB_1RF0LF_0RA1LD_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19936_11 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1LB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1RB_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19936_12 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB1RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB1LE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19936_13 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19936_14 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LE1RD_1LE0LG_1RB0LF_1LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_0RE1LD_1RE0RG_1LB0RF_1RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
