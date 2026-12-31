(* SBC7_15721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15721_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1RE_0LA1RE_0RF0LB_1RA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_15721_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1RF_1LE---_1LB0LA_1RE0RA_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD1LF_1RE---_1RB0RA_1LE0LA_1RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_02 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD0LA_1LE---_1LF1LG_1RB0LE_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD0RA_1RE---_1RF1RG_1LB0RE_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_03 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD0LA_1LE---_1LF1LG_1RB0LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD0RA_1RE---_1RF1RG_1LB0RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_04 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD0LF_1LE---_1LF1LG_1RB0LE_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD0RF_1RE---_1RF1RG_1LB0RE_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_05 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD0LF_1LE---_1LF1LG_1RB0LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD0RF_1RE---_1RF1RG_1LB0RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_06 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD0LG_1LE---_1LF1LG_1RB0LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD0RG_1RE---_1RF1RG_1LB0RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_07 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD0LA_1LE---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD0RA_1RE---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_08 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD0LF_1LE---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD0RF_1RE---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15721_09 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD0LG_1LE---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD0RG_1RE---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15721_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RD_0LE1LB_1LA0RF_1RG0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0LD_0RE1RB_1RA0LF_1LG0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_15721_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RE_0LA1LE_1RF0LG_1RA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15721_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE---_1LF0LC_1RF0RA_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15721_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0RE0LD_1RF1LF_0LA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15721_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
