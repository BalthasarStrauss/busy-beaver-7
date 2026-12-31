(* SBC7_16533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16533_00 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RD_0LE1LB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD0LD_0RE1RB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16533_01 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RD_0LE1LB_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD0LD_0RE1RB_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16533_02 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RF_0LE0LB_1LB1LC_0LA1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD0LF_0RE0RB_1RB1RC_0RA1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16533_03 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RF_0LE0LB_1RA1LC_0LA1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD0LF_0RE0RB_1LA1RC_0RA1LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16533_04 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RB_0RE0LE_0LB1RE_1LD0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD1LB_0LE0RE_0RB1LE_1RD0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16533_05 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RF_0LE0RG_1RB1LA_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16533_06 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RF_0LE0RG_1RG1LA_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16533_07 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD1RF_0RD0LE_1LB0LB_0RA0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1RD1LF_0LD0RE_1RB0RB_0LA0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16533_08 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1RF_0LD0LE_1LB0LB_0RA0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1LF_0RD0RE_1RB0RB_0LA0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16533_09 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1RF_0LE0LB_1LB0LE_0RA0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1LF_0RE0RB_1RB0RE_0LA0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16533_10 : ~halts (TM_from_str "1RB1LG_0RC1LG_0LD1RB_0RE0LF_1LF0RF_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0RD1LB_0LE0RF_1RF0LF_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16533_11 : ~halts (TM_from_str "1RB1LG_0RC1LG_0LD1RB_0RE0LF_1LF1LB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0RD1LB_0LE0RF_1RF1RB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16533_12 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD0LB_1LE1RB_0LF---_0LA0LE_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD0RB_1RE1LB_0RF---_0RA0RE_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16533_13 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD0LD_1LE1RB_0LF0RC_0LA---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD0RD_1RE1LB_0RF0LC_0RA---_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_16533_14 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD0LE_1RE1RB_0LF---_0LA1LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD0RE_1LE1LB_0RF---_0RA1RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.
