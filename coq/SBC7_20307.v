(* SBC7_20307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20307_00 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_1LE0RC_1LF1LG_1RB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_1RE0LC_1RF1RG_1LB0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20307_01 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_1LE0RC_1RF1LG_---0RA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_1RE0LC_1LF1RG_---0LA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20307_02 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_1LE0RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_1RE0LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20307_03 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_1LE0RE_1RF1LG_---0RA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_1RE0LE_1LF1RG_---0LA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20307_04 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_1LE1RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_1RE1LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_20307_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD1LB_1RA0LG_0RB0RD_1LB0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RE_0RD1RB_1LA0RG_0LB0LD_1RB0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20307_06 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE1LD_0LC1LE_0RA1RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_20307_07 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RF1LD_1LE---_0RA0LG_1RE0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RF_1LF1RD_1RE---_0LA0RG_1LE0LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [1;0;0] [1] [0;1;0;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20307_08 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RD0LB_1RE1RE_0RA0LE_1LG---_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_20307_09 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0LD_1LB0RC_---0RA_0LD1RA_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE0RD_1RB0LC_---0LA_0RD1LA_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_20307_10 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0LD_1LB0RC_---0RA_0LD1RA_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE0RD_1RB0LC_---0LA_0RD1LA_0LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20307_11 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE0LF_0LC1LB_0RA0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE0RF_0RC1RB_0LA0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20307_12 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE0RA_0LC1LB_0RA0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE0LA_0RC1RB_0LA0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20307_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_0RA0LG_0RG0LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_0LA0RG_0LG0RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20307_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LD_1LE1LA_0RA0LG_0RD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RD_1RE1RA_0LA0RG_0LD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
