(* SBC7_16479.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16479) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16479_00 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1LC_1RA1RE_1RF0RF_0LG1RF_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_01 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RD_0RE0LF_1LF0RF_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD1LD_0LE0RF_1RF0LF_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_02 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RD_0RE0LF_1LF0RF_0LA1LD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD1LD_0LE0RF_1RF0LF_0RA1RD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_03 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RD_0RE0LF_1LF0RF_0LA1RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD1LD_0LE0RF_1RF0LF_0RA1LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_04 : ~halts (TM_from_str "1RB1LG_0LC---_0RE1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LE1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_05 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1RD_0RC0LF_0RE1LF_0LA0RA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RE1LD_0LC0RF_0LE1RF_0RA0LA_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_06 : ~halts (TM_from_str "1RB1LG_0LC---_1LE1RD_0RE0LF_1LF0RF_0LA1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RE1LD_0LE0RF_1RF0LF_0RA1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16479_07 : ~halts (TM_from_str "1RB1LG_0LC---_1LF0LD_1RE1LC_0RC0LG_1RF1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_08 : ~halts (TM_from_str "1RB1LG_0LC---_1LF1RD_1RE0LE_0RC0RB_0RA0RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16479_09 : ~halts (TM_from_str "1RB1LG_0LC---_1RB1LD_0RE1RG_1RF1RE_1RC1RD_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_10 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0RB_0RE0LF_1LF0RF_0LA1RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LD0LB_0LE0RF_1RF0LF_0RA1LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16479_11 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0RB_1RE0RD_1LF0RC_1RD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16479_12 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1RD_0RE0LF_1LF0RF_0LA0RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LD1LD_0LE0RF_1RF0LF_0RA0LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_13 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16479_14 : ~halts (TM_from_str "1RB1LG_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
