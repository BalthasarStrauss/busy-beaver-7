(* SBC7_4588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_00 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_0RA1LF_0LG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_0LA1RF_0RG1LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_01 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_0RA1LF_1LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_0LA1RF_1RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_02 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1LF0RA_1LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1RF0LA_1RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_03 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1LF0RA_1LG1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1RF0LA_1RG1LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1LF0RD_1LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1RF0LD_1RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_05 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1LF1LF_1LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1RF1RF_1RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_06 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1LF1LG_1LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1RF1RG_1RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_07 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1RD1LE_1RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1LD1RE_1LG1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4588_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0LE0LB_1RD1LF_1LG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0RE0RB_1LD1RF_1RG1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4588_09 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1LE0LD_1RA0LD_1RG---_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4588_10 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RC_1RA0LE_1LD0LE_1RG---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4588_11 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_0LE---_1RG0RF_1LB0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4588_12 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_0LE---_1RG0RF_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4588_13 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_1LE---_1RA0LC_0LA0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4588_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1RD_1LE---_1RA0LC_0LA0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
