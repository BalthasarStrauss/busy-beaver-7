(* SBC7_17687.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17687) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_1RA1LF_0LB1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_1LA1RF_0RB1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LC_1LB0RC_1LF0RG_1RD0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RC_1RB0LC_1RF0LG_1LD0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LC0RG_0LB1LA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RC0LG_0RB1RA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LF_1LB0RC_1LF0LB_1LG1LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RF_1RB0LC_1RF0RB_1RG1RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17687_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RB_1LE1LF_0RG1LF_0LB0LA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LB_1RE1RF_0LG1RF_0RB0RA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17687_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LD_1LB1LC_1LA0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RD_1RB1RC_1RA0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0RG_1LB1LC_0LA1RB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0LG_1RB1RC_0RA1LB_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE1RB_0RF1LC_1RE0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE1LB_0LF1RC_1LE0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_17687_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_1LE1LG_1LF1RE_0RD0LD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_1RE1RG_1RF1LE_0LD0RD_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_17687_09 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RB_1LE0LB_1RF1LC_1LB0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LB_1RE0RB_1LF1RC_1RB0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17687_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1RB_0RG1LF_1LD0LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1LB_0LG1RF_1RD0RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1RB_1LB1LC_0LA0RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE1LB_1RB1RC_0RA0LG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_12 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LC_1LE0RC_0RA0LF_1LB0LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RC_1RE0LC_0LA0RF_1RB0RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17687_13 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RA_1LE0RC_0LF0LF_1LB1LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LA_1RE0LC_0RF0RF_1RB1RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_17687_14 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0RA_1LE0RE_0LF0LC_0LG0LE_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_0LD0LA_1RE0LE_0RF0RC_0RG0RE_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;0;1;0;0] [0;1] [0;1;0;0] 15000%N. Qed.
