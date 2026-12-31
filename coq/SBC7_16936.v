(* SBC7_16936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=01110 d1=01010 d1a=- *)
Lemma sbc7_16936_00 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RE1LD_1LB0LG_0RF0LB_1RA0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1LE1RD_1RB0RG_0LF0RB_1LA0LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;1;1;0] [0;1;0;1;0] [1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=01110 d1=01010 d1a=- *)
Lemma sbc7_16936_01 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RE1LD_1LB1LG_0RF0LB_1RA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1LE1RD_1RB1RG_0LF0RB_1LA0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;1;1;0] [0;1;0;1;0] [1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16936_02 : ~halts (TM_from_str "1RB1RE_0LC1LF_0LA1RD_0RE0LD_1LC1RA_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16936_03 : ~halts (TM_from_str "1RB1RE_0LC1LF_1LD1LC_0RA1LF_0RA0LD_0LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1RD1RC_0LA1RF_0LA0RD_0RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16936_04 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB0RA_0RA1RB_0LC0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_1RB0LA_0LA1LB_0RC0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16936_05 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB0RA_0RA1RB_0RG0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_1RB0LA_0LA1LB_0LG0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16936_06 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RA_0RA1RB_0LC0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LA_0LA1LB_0RC0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16936_07 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RA_0RA1RB_0RG0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LA_0LA1LB_0LG0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16936_08 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LD0RC_0LE0RG_1RF0LF_1RB0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16936_09 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16936_10 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16936_11 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1RF1LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1LF1RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16936_12 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1RF1LB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1LF1RB_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16936_13 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1RF1LB_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1LF1RB_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16936_14 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1RF1LB_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1LF1RB_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
