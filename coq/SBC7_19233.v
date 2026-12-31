(* SBC7_19233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19233_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF1LF_1RC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19233_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE0LD_0LC0LF_1RA0LA_0LA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LE0RD_0RC0RF_1LA0RA_0RA0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19233_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RE0LD_0LC0LF_1RA0LA_0LA0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_0LE0RD_0RC0RF_1LA0RA_0RA0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19233_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19233_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19233_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LC1RD_0RA1LE_1RA0LF_1LE0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19233_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LA_0RF0RA_1RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RA_0LF0LA_1LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19233_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19233_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19233_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_19233_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_19233_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LA_1RF0RA_0LE0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RA_1LF0LA_0RE0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19233_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LD_0RF0RA_1RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RD_0LF0LA_1LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19233_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LD_1RF0RA_0LE0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RD_1LF0LA_0RE0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_19233_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LD_1RF0RA_0LE0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RD_1LF0LA_0RE0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
