(* SBC7_10867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10867_00 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LD1LE_0LB1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10867_01 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RE_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10867_02 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RE_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10867_03 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RE_1LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10867_04 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10867_05 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE---_0RA1LB_0RG0RF_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10867_06 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE0LG_0LC1LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10867_07 : ~halts (TM_from_str "1RB1RC_0LC0LE_1RF1RD_0LE1RB_0LC1LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10867_08 : ~halts (TM_from_str "1RB1RC_0LC0LF_0LG0RD_1RE0LG_1LB1LA_1LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_0RG0LD_1LE0RG_1RB1RA_1RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10867_09 : ~halts (TM_from_str "1RB1RC_0LC0LF_0LG0RD_1RE0RB_1LB1LA_1LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_0RG0LD_1LE0LB_1RB1RA_1RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10867_10 : ~halts (TM_from_str "1RB1RC_0LC0LF_0LG0RD_1RE0RD_1LB1LA_1LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_0RG0LD_1LE0LD_1RB1RA_1RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10867_11 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LE0RD_1RC0RA_1LG1LF_1LE---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RE0LD_1LC0LA_1RG1RF_1RE---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10867_12 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE0LG_1LB1LA_1LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE0RG_1RB1RA_1RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10867_13 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE0RB_1LB1LA_1LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE0LB_1RB1RA_1RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10867_14 : ~halts (TM_from_str "1RB1RC_0LC0LF_1LG0RD_1RE0RD_1LB1LA_1LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RF_1RG0LD_1LE0LD_1RB1RA_1RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
