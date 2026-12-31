(* SBC7_15172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15172_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_0RE---_1LF0LE_1LB1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_0LE---_1RF0RE_1RB1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15172_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1LE0LA_0LF0RE_1LA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1RE0RA_0RF0LE_1RA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15172_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_1RE0LE_1LF0RA_1LD1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_1LE0RE_1RF0LA_1RD1LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_15172_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LD_0RE1LF_0RE1RA_1LB---_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15172_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_0LE0LF_1RD1RF_0LB---_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_0RE0RF_1LD1LF_0RB---_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15172_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_0RF0LB_0LD1LG_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_0LF0RB_0RD1RG_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15172_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_1RF0LB_0LC0RA_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_1LF0RB_0RC0LA_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15172_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_1RF0LB_0LD0RA_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_1LF0RB_0RD0LA_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15172_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_1LE0RE_1RF0LC_0LE1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15172_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LD_1LB0LA_0RB---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RD_1RB0RA_0LB---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15172_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LD_1LB1LG_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RD_1RB1RG_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15172_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LD_1LB1LG_1RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RD_1RB1RG_1LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15172_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LD_1LB1LG_1RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RD_1RB1RG_1LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15172_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1LD_0RE---_0LC1LC_1RB0LB_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF1RD_0LE---_0RC1RC_1LB0RB_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15172_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1RD_1RG0LE_0RA1LF_0LD---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
