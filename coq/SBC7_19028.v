(* SBC7_19028.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19028) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19028_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_1LE---_1RF0LF_0LG0RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_1RE---_1LF0RF_0RG0LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19028_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF0LD_1LE1RE_1RB0LC_0LA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF0RD_1RE1LE_1LB0RC_0RA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE0RE_0LB1RB_0LG1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE0LE_0RB1LB_0RG1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE0RE_0LB1RB_0LG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE0LE_0RB1LB_0RG1LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE0RE_0LB1RB_1LG1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE0LE_0RB1LB_1RG1LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE0RE_0LB1RB_1LG1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE0LE_0RB1LB_1RG1LE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE1LG_0LB1RB_0LG1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE1RG_0RB1LB_0RG1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE1LG_0LB1RB_1RB1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE1RG_0RB1LB_1LB1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19028_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE1LG_0LB1RB_1RE1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE1RG_0RB1LB_1LE1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19028_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LA---_0LB1LF_0LG0LB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RA---_0RB1RF_0RG0RB_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19028_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_0LE1LG_0RC0LB_1LE0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_0RE1RG_0LC0RB_1RE0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19028_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_0LG1LB_0LB0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_0RG1RB_0RB0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19028_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RB0LF_1RD0LA_0LE0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LB0RF_1LD0RA_0RE0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19028_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RB0LF_1RD0LA_0LG0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LB0RF_1LD0RA_0RG0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19028_14 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RB0LF_1RD0LA_0LG1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LB0RF_1LD0RA_0RG1RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.
