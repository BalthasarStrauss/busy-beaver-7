(* SBC7_17182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17182_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0RD_0RG1LE_1LA---_0RC0LF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17182_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LB0LD_1LE1RC_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RB0RD_1RE1LC_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17182_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_1LE---_1RF1LB_0RB0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_1RE---_1LF1RB_0LB0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17182_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_1LE---_1RF1LB_0RB1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_1RE---_1LF1RB_0LB1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1111 d1=0101 d1a=- *)
Lemma sbc7_17182_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE1LD_1LE0LB_1RF1LB_0RB1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE1RD_1RE0RB_1LF1RB_0LB1LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17182_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_1LE---_0LF0RG_1RG0LD_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_1RE---_0RF0LG_1LG0RD_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17182_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RC1LD_1LE---_1RB0LB_1RG0LC_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LC1RD_1RE---_1LB0RB_1LG0RC_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17182_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RC1LD_1LE---_1RB0LB_1RG0LC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LC1RD_1RE---_1LB0RB_1LG0RC_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17182_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE0RC_1LA0LG_0LD0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE0LC_1RA0RG_0RD0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17182_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE1LG_1LF0LG_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_1RE1RG_1RF0RG_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17182_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF1LD_1LE---_1RB0LC_0LB1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF1RD_1RE---_1LB0RC_0RB1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17182_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF1LD_1LE---_1RB0LC_0LB1LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF1RD_1RE---_1LB0RC_0RB1RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17182_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF1LD_1LE---_1RB0LC_0LB1LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF1RD_1RE---_1LB0RC_0RB1RG_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17182_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF1LD_1LE0LG_1RB0LC_0LB1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LF1RD_1RE0RG_1LB0RC_0RB1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17182_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RG0LD_1LE1LB_1LA0LG_1RB---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0LG0RD_1RE1RB_1RA0RG_1LB---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
