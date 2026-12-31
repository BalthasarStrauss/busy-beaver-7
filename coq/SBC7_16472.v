(* SBC7_16472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16472_00 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LG_0RE0LB_1LA0LB_0LC0LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RG_0LE0RB_1RA0RB_0RC0RE_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16472_01 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD0LG_1LE0RE_0LB1LC_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD0RG_1RE0LE_0RB1RC_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16472_02 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_0LG1LE_1LF0LA_0LC0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_0RG1RE_1RF0RA_0RC0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16472_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RG_1RA0LE_1RA1LC_1RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16472_04 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RF_0LA0LE_---1LF_1LG1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD0LF_0RA0RE_---1RF_1RG1LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16472_05 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RF_0LA0LE_---1RD_1LG1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD0LF_0RA0RE_---1LD_1RG1LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16472_06 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD1LE_---0RC_0LA0RE_0LG0LB_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD1RE_---0LC_0RA0LE_0RG0RB_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16472_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LB0RF_1RA0LE_1LC0RG_---1RG_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16472_08 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LB0RG_1RA0LE_1LC0RF_0RD1RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16472_09 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LB0RG_1RA0LE_1LC0RF_0RD1RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16472_10 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LB1RG_1RA0LE_1LC0RF_0RD1RF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16472_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD---_1LE0RF_0RA0LG_0LB0RG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD---_1RE0LF_0LA0RG_0RB0LG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16472_12 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD---_1LE0RG_0RA0LF_0LB0LC_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD---_1RE0LG_0LA0RF_0RB0RC_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16472_13 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD---_1RE0RD_1LF0LG_1LG0LE_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD---_1LE0LD_1RF0RG_1RG0RE_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16472_14 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
