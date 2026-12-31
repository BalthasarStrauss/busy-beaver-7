(* SBC7_17567.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17567) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RB_0RA1LF_0LB1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LB_0LA1RF_0RB1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE1RG_1RA1LF_0LB1LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE1LG_1LA1RF_0RB1RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17567_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0RG_0RC1LF_0LG0LA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0LG_0LC1RF_0RG0RA_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E G [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17567_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LF_1RE0LC_1LC1RC_0LC1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1RF_1LE0RC_1RC1LC_0RC1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LC0RC_0LB1LA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RC0LC_0RB1RA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LC0RF_0LB1LA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RC0LF_0RB1RA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17567_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LE0RA_0RG0LF_1LB1LC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RE0LA_0LG0RF_1RB1RC_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17567_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LD_1LB1LC_1LA0RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RD_1RB1RC_1RA0LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17567_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RA_0LE0LA_1LF1LC_0LB0LF_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LA_0RE0RA_1RF1RC_0RB0RF_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1RB_1LB1LC_0LA0RD_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE1LB_1RB1RC_0RA0LD_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_10 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LA_1LE0RC_1RA0LF_1LB1LC_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RA_1RE0LC_1LA0RF_1RB1RC_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RC_1LE0RC_0LF0LF_1LB1LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LC_1RE0LC_0RF0RF_1RB1RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17567_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LA_1LD0LE_0LF0LG_1LA0RA_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RA_1RD0RE_0RF0RG_1RA0LA_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_13 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0RF_0LE0RG_0RA1LC_0LD1LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1RD0LF_0RE0LG_0LA1RC_0RD1RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17567_14 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RA_1LE0LG_1RB0LF_1LD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1LD0LA_1RE0RG_1LB0RF_1RD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
