(* SBC7_15023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15023_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1LC_1RG1LE_1RF0LC_1LB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15023_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LE---_1RB1RF_0LC1LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RE---_1LB1LF_0RC1RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15023_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LD_1LB1LF_0LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE0RD_1RB1RF_0RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15023_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LD_1LB1LG_0LD1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE0RD_1RB1RG_0RD1RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15023_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LG_0LF0LE_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE0RG_0RF0RE_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15023_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LG_1LB1LF_0LD1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE0RG_1RB1RF_0RD1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15023_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1LG_1LB0LA_0LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE1RG_1RB0RA_0RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15023_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1LG_1LB0LA_1LG0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE1RG_1RB0RA_1RG0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15023_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1LG_1LB0LA_1LG1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_1RE1RG_1RB0RA_1RG1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15023_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA1LD_1LE0LF_1RB0LB_0RD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA1RD_1RE0RF_1LB0RB_0LD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15023_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LA_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RA_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15023_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LD_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RD_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15023_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15023_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---1LA_1RG1LA_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---1RA_1LG1RA_1LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_15023_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_1RE1LE_1LB1LA_1RG1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
