(* SBC7_14484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14484_00 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD1RD_1RE0LE_0RA0LF_1RG1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14484_01 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA0LF_1LD0LG_1LC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LE_1LA0RF_1RD0RG_1RC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14484_02 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA0LF_1LD0LG_1LC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LE_1LA0RF_1RD0RG_1RC0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14484_03 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA0LF_1LD0LG_1LC1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LE_1LA0RF_1RD0RG_1RC1RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14484_04 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_1RE0LE_1LC0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LF_1LE0RE_1RC0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14484_05 : ~halts (TM_from_str "1RB0RA_1LB1LC_1LD0LG_1LE0RE_1RF0LC_0LA0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB1RC_1RD0RG_1RE0LE_1LF0RC_0RA0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14484_06 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LD1RC_0RG1LE_---1LF_1LB0RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RB_0RD1LC_0LG1RE_---1RF_1RB0LG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14484_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0LD_1LE0RB_1LF0LG_1LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_1LF0RD_1RE0LB_1RF0RG_1RB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LE0LD_1RA1LF_0RD1RE_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_09 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA1LE_0RG1RF_0RD1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_10 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA1LG_---1RC_0RD1RF_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_11 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA1LG_---1RF_0RD---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_12 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA1LG_---1RF_0RD0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA1LG_---1RF_0RD0LB_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14484_14 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LF0LD_1RA1LG_1LC1RF_0RD---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
