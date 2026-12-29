(* SBC7_1720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1720_00 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LD_1RE0LC_1LF1RE_0RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1720_01 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LE_1LE0RE_0LF0RG_1RG1LF_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RE_1RE0LE_0RF0LG_1LG1RF_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1720_02 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LE_1RE1RG_0RA0RF_1RD0RE_1LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1720_03 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1LE1LA_1RF0RE_1LG1RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RG_1RE1RA_1LF0LE_1RG1LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1720_04 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LA_0RF0RE_1RG0RE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1720_05 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LA_1RF0RE_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1720_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LC_1RF0RE_0RA0RC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1720_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LC_1RF0RE_0RA1RG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1720_08 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LC_1RF0RE_1RA0RC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1720_09 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LC_1RF0RE_1RA1RG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1720_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1720_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0RF_1LA0RF_1RD1RD_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RG_1LE0LF_1RA0LF_1LD1LD_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1720_12 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0RF_1LA1LF_1LF1RD_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RG_1LE0LF_1RA1RF_1RF1LD_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1720_13 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE0RF_1LA1LF_1RD1RD_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RG_1LE0LF_1RA1RF_1LD1LD_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_1720_14 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LG_1RE1RD_1RF0LD_1RA0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
