(* SBC7_13395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13395_00 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13395_01 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13395_02 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13395_03 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LG0RD_1RE---_0LE1LF_1LC1RB_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RG0LD_1LE---_0RE1RF_1RC1LB_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13395_04 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RD0RC_1LE1LF_1LA0LF_0LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1LD0LC_1RE1RF_1RA0RF_0RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_05 : ~halts (TM_from_str "1RB0LC_0LC0RB_1RE1LD_0LE0RB_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1LE1RD_0RE0LB_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_06 : ~halts (TM_from_str "1RB0LC_0LC0RB_1RE1LD_0LE0RB_1RF0LG_1LA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1LE1RD_0RE0LB_1LF0RG_1RA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_07 : ~halts (TM_from_str "1RB0LC_0LC0RB_1RE1LD_0LE1LB_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1LE1RD_0RE1RB_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_08 : ~halts (TM_from_str "1RB0LC_0LC0RB_1RE1LD_0LE1LG_1RF0LB_1LA1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1LE1RD_0RE1RG_1LF0RB_1RA1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_09 : ~halts (TM_from_str "1RB0LC_0LC0RB_1RE1LD_0LE1RF_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1LE1RD_0RE1LF_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_10 : ~halts (TM_from_str "1RB0LC_0LC0RC_0LD0RC_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_0RD0LC_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13395_11 : ~halts (TM_from_str "1RB0LC_0LC0RC_0LF0RD_1RE1LB_1LF0RD_1RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_0RF0LD_1LE1RB_1RF0LD_1LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13395_12 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LF1RD_0RE0RB_1LA0RG_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13395_13 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LF1RD_0RE0RB_1LA1RG_0LD0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13395_14 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LF1RD_0RE1RC_1LA0RG_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
