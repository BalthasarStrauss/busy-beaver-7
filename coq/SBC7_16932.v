(* SBC7_16932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_16932_00 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LE1LD_0LB---_1LF0RC_1LA0RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1RE1RD_0RB---_1RF0LC_1RA0LG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16932_01 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LE1LD_1LE---_1RF0LC_0LG0RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16932_02 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LG1LD_1LE---_1RF0LC_1LE0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16932_03 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LG1LD_1LE---_1RF0LC_1LE0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16932_04 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RD1LB_0RA---_1RF0RB_1RC1LE_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16932_05 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1LD_1LE1LF_0LC0LB_0RA---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1RD_1RE1RF_0RC0RB_0LA---_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16932_06 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RF1RD_0LE1RA_1LB0LF_0RD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LG_1LF1LD_0RE1LA_1RB0RF_0LD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16932_07 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RG0RD_1LE1RF_0LF---_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16932_08 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RG1RD_1LE1RF_0LF0LF_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16932_09 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LC_1RG0LE_0RA0RF_1LB0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16932_10 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_1RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16932_11 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD0LC_0RE1RG_0LF1RG_1LC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_16932_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA0LE_0RC0LF_1LB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA0RE_0LC0RF_1RB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_16932_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA0LE_0RC0LF_1LG0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA0RE_0LC0RF_1RG0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_16932_14 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA0LE_0RC0LF_1LG0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA0RE_0LC0RF_1RG0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
