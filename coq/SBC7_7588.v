(* SBC7_7588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7588_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE0RB_1RB1LF_0LA---_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE0LB_1LB1RF_0RA---_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_7588_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_0RE1LE_0LA1LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_0LE1RE_0RA1RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7588_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RB_1RE0RB_---1LF_0LA0RE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LB_1LE0LB_---1RF_0RA0LE_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7588_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RE_0LA0LD_0LF0RE_1LB1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LE_0RA0RD_0RF0LE_1RB1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7588_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RE_0LA0LD_0RF1RF_0LB0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LE_0RA0RD_0LF1LF_0RB0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7588_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RE_0LA0RE_1LG0LF_0LD0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LE_0RA0LE_1RG0RF_0RD0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7588_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RE_0LA1RF_0RC0LD_1LB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LE_0RA1LF_0LC0RD_1RB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7588_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RE_0LA1RF_0RC0LD_1LB0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LE_0RA1LF_0LC0RD_1RB0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7588_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD1RF_1LE0LD_0LA0LA_0RE1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD1LF_1RE0RD_0RA0RA_0LE1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7588_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD0RE_0LA1LD_0LF1RE_0RD1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD0LE_0RA1RD_0RF1LE_0LD1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7588_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD0RE_0LA1LD_0LF1RE_1RB1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD0LE_0RA1RD_0RF1LE_1LB1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_7588_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD0RG_1LE0LD_0LA1LF_1LE---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD0LG_1RE0RD_0RA1RF_1RE---_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_7588_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD0RG_1LE0LD_0LA1LF_1LE---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD0LG_1RE0RD_0RA1RF_1RE---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_7588_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD0RG_1LE0LD_1LA1LF_1LE---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD0LG_1RE0RD_1RA1RF_1RE---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7588_14 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD1LD_0RE0LF_1LF1RD_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD1RD_0LE0RF_1RF1LD_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
