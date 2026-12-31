(* SBC7_13132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13132_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RG_1RA1LF_0RG0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_1LE0LA_1RF0LF_0LB0RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_1RE0RA_1LF0RF_0RB0LG_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RF_0RE1LA_1LF0LG_0LG1LB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LF_0LE1RA_1RF0RG_0RG1RB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_03 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RG_1RE1LA_1LE0LF_1RB1LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LG_1LE1RA_1RE0RF_1LB1RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13132_04 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LB_1LE1LA_0LF0RG_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RB_1RE1RA_0RF0LG_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13132_05 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LE1RB_0LF0RF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RE1LB_0RF0LF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13132_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RG_1LE1LG_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LG_1RE1RG_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_13132_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RG_1LE1RB_0LF0LG_1LC0LA_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_08 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1LB0RE_1LF0LA_1LD0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1RB0LE_1RF0RA_1RD0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_09 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RB_0RD1LE_0LF0RA_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LB_0LD1RE_0RF0LA_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13132_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LE0RA_1LG0LF_1LB1LC_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RE0LA_1RG0RF_1RB1RC_0LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13132_11 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LE_1LE1LF_0RG1LF_0LB0LA_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RE_1RE1RF_0LG1RF_0RB0RA_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_12 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1LA_0RE0LF_1LF1LG_0LG0RG_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13132_13 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RE_0LF0RG_1LC0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LE_0RF0LG_1RC0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13132_14 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LF0RA_0RE1RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RF0LA_0LE1LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
