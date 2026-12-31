(* SBC7_17358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17358_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1LF1LE_1LD0LD_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1RF1RE_1RD0RD_1RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17358_01 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1RD_1LA0RE_0RB1RB_0LG0LC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF1LD_1RA0LE_0LB1LB_0RG0RC_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17358_02 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0RE1LF_0RC1RE_0LG0LD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1RD_0LE1RF_0LC1LE_0RG0RD_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17358_03 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RC1LE_0LB1RE_1RG0LG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LC1RE_0RB1LE_1LG0RG_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17358_04 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0LD_1LE1LB_0RF1LF_1LD1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0RD_1RE1RB_0LF1RF_1RD1LG_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17358_05 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_0LF0RC_1RA1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_0RF0LC_1LA1RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17358_06 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LE1LG_1RF0LC_1RB0RC_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RE1RG_1LF0RC_1LB0LC_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17358_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0LB_0LG0LB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0RB_0RG0RB_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17358_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0LD_1LE0RB_0LF1LG_1RE0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RG0RD_1RE0LB_0RF1RG_1LE0LA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17358_09 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0LD_1LE1LG_0LF1LG_1RE0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RG0RD_1RE1RG_0RF1RG_1LE0LA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17358_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RA_0RE1RA_1LE1RF_0LC0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LA_0LE1LA_1RE1LF_0RC0RG_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17358_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RB0LE_1LF1LD_0RE0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LB0RE_1RF1RD_0LE0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17358_12 : ~halts (TM_from_str "1RB---_1RC1LE_0LD1RF_0LF1LE_0RF0LD_1LG0RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0RD1LF_0RF1RE_0LF0RD_1RG0LA_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17358_13 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_1LA0RE_1RC1RF_1LB0RG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_1RA0LE_1LC1LF_1RB0LG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_17358_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LD0LC_0RE1LB_1RF---_0RG0RA_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_0RD0RC_0LE1RB_1LF---_0LG0LA_0LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.
