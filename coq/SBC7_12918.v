(* SBC7_12918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12918_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1LA1RE_1LF1RE_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1RA1LE_1RF1LE_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12918_01 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1RE1LE_1LF0LB_1RD1LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1LE1RE_1RF0RB_1LD1RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12918_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RG_1LE0LD_0LF1LA_0RB0RD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12918_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0RD_0RG0RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12918_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RG0RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12918_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_1RC0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12918_06 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1LG_0LE0RA_1LF1RG_1RD0LE_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12918_07 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RE_1LE0RA_0RF0LB_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12918_08 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_1LF1LE_1LD0LD_1LA0RC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_1RF1RE_1RD0RD_1RA0LC_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12918_09 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_1LF1LE_1LD0LD_1LA0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_1RF1RE_1RD0RD_1RA0LG_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12918_10 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_1LF1LE_1LD0LD_1LA0RG_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_1RF1RE_1RD0RD_1RA0LG_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12918_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_0LF0LC_0RD1RG_0RB0RA_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12918_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LG_1RF0LE_1LC0RD_0RD0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RG_1LF0RE_1RC0LD_0LD0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12918_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RA_0LA1LE_1RB1LF_0LC0LG_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LA_0RA1RE_1LB1RF_0RC0RG_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12918_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_0LG0LE_1LD1RF_0RC1RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
