(* SBC7_2611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2611_00 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD1RA_1RE1LG_1LF0LD_---0LA_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2611_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD1RF_1RE0LD_1LE0LA_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2611_02 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD1RF_1RE0LE_1LE0LA_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2611_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_0RD0LB_1LE1RF_0LF0RA_1RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2611_04 : ~halts (TM_from_str "1RB0LD_0RC0RB_0RD1LE_1LB1RA_0LF---_0LG1RD_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2611_05 : ~halts (TM_from_str "1RB0LD_0RC0RB_0RD1RG_1RE1LD_1LA1RF_0RG0RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_2611_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE---_0LF0LC_1LG0LB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE---_0RF0RC_1RG0RB_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_2611_07 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE---_0LF0LC_1LG0LB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE---_0RF0RC_1RG0RB_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_2611_08 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE---_0LF0LC_1LG1LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE---_0RF0RC_1RG1RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_2611_09 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE---_0LF0LC_1LG1LD_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE---_0RF0RC_1RG1RD_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_2611_10 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1RE---_1RF1LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2611_11 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0LE_1LG1LF_0LA---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0RE_1RG1RF_0RA---_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2611_12 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0LE_1LG1LF_0LA---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0RE_1RG1RF_0RA---_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2611_13 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0RA_1LG1LF_0LA---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0LA_1RG1RF_0RA---_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2611_14 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0RG_1LG1LF_0LA---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0LG_1RG1RF_0RA---_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
