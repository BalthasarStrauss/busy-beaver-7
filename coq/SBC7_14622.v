(* SBC7_14622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14622_00 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LG0RD_1RE1LB_1LB0RA_---1LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_0RG0LD_1LE1RB_1RB0LA_---1RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14622_01 : ~halts (TM_from_str "1RB0RC_0LC1RF_0RD1LC_1LF0RE_1LA0LB_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14622_02 : ~halts (TM_from_str "1RB0RC_0LC1RF_0RD1LC_1LF0RE_1LA0LD_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14622_03 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE0LD_1LC1RD_1RF0RB_1RA1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14622_04 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LB0LF_0RD0LA_0RC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RB0RF_0LD0RA_0LC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14622_05 : ~halts (TM_from_str "1RB0RC_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14622_06 : ~halts (TM_from_str "1RB0RC_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_14622_07 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RA0RD_1RE0LF_1LD0LG_1LE---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LA0LD_1LE0RF_1RD0RG_1RE---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14622_08 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB0LF_0RD0LA_0RC---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB0RF_0LD0RA_0LC---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14622_09 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB0LF_0RD0LA_0RC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB0RF_0LD0RA_0LC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14622_10 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB0LF_0RD0LA_0RC0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB0RF_0LD0RA_0LC0RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14622_11 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB0LF_0RD0LB_0RC---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB0RF_0LD0RB_0LC---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14622_12 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LB1LF_0RD0LA_1RE---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RB1RF_0LD0RA_1LE---_0RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14622_13 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF1LD_1LE0LB_0RD1LB_0RA---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF1RD_1RE0RB_0LD1RB_0LA---_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14622_14 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RF1LD_1LE0LB_0RD1LB_0RA---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LF1RD_1RE0RB_0LD1RB_0LA---_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
