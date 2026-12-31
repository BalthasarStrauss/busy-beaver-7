(* SBC7_13704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_00 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LE0RD_0LE1LC_1RF1LG_0RB---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RE0LD_0RE1RC_1LF1RG_0LB---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_01 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LE0RD_0LE1LC_1RF1LG_0RB---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RE0LD_0RE1RC_1LF1RG_0LB---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_02 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LE0RD_0LE1LD_1RF1LG_0RB---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RE0LD_0RE1RD_1LF1RG_0LB---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_03 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LE0RD_0LE1RE_1RF1LG_0RB---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RE0LD_0RE1LE_1LF1RG_0LB---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_04 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LE0RD_0LE1RE_1RF1LG_0RB---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RE0LD_0RE1LE_1LF1RG_0LB---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LE1RD_0RF0LE_1RF0LE_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13704_06 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LF0RD_0LF0LE_0RB---_1RE1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0RF0LD_0RF0RE_0LB---_1LE1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13704_07 : ~halts (TM_from_str "1RB0LD_1LC0RC_0LG1RD_0RE0LC_1LF1RA_0LA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13704_08 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RE1RD_0RE0LC_1LF1RG_0LA---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13704_09 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RE1RD_0RE0LC_1LF1RG_0LA---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13704_10 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_0LE1LG_1LA0RC_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LF1RD_0RE1RG_1RA0LC_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13704_11 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_1RE1RB_0RA0LA_1LD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13704_12 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RF1LD_1RE1RB_0RA0LA_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13704_13 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1LD_1LE0LF_0RD0RA_1LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LG1RD_1RE0RF_0LD0LA_1RA---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_13704_14 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1LD_1LE0LF_0RD1RA_1LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_0LG1RD_1RE0RF_0LD1LA_1RA---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.
