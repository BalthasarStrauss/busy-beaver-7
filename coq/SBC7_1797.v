(* SBC7_1797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1797_00 : ~halts (TM_from_str "1RB0LC_0LB0LC_0LD1LA_1RE---_1RF0RF_1RG1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1797_01 : ~halts (TM_from_str "1RB0LC_0LB0LC_0LD1RG_1LE0RE_0RF0LG_1RD1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0RC_0RD1LG_1RE0LE_0LF0RG_1LD1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1797_02 : ~halts (TM_from_str "1RB0LC_0LB0LC_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1797_03 : ~halts (TM_from_str "1RB0LC_0LB0LC_1LD---_1RE0LG_1LF1RE_0RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1797_04 : ~halts (TM_from_str "1RB0LC_0LB0LC_1LD0RE_1LE0LG_1RF0LC_1LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0RC_1RD0LE_1RE0RG_1LF0RC_1RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1797_05 : ~halts (TM_from_str "1RB0LC_0LB0LC_1LD0RE_1LE0LG_1RF0LC_1LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0RC_1RD0LE_1RE0RG_1LF0RC_1RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1797_06 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LC_1RE1LA_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1797_07 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LC_1RE1LB_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1797_08 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LD_0RE0LG_1RF0LC_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1797_09 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LD_0RE0LG_1RF1RB_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1797_10 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1797_11 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1797_12 : ~halts (TM_from_str "1RB0LC_0LB0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1797_13 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD0LA_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD0RA_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1797_14 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD1RF_0RE0LG_1RF---_1LD1RB_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD1LF_0LE0RG_1LF---_1RD1LB_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
