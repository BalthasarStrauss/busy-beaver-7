(* SBC7_5200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5200_00 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RD_1RA0LD_1RA0RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5200_01 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RD_1RA0LD_1RA0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5200_02 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RD_1RA0LD_1RA0RG_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5200_03 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RD_1RA0LD_1RA0RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5200_04 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RG_1LC0LE_1RB0RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LF0RD_1RE1LG_1RC0RE_1LB0LD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5200_05 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RG_1LC0LE_1RB0RD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LF0RD_1RE1LG_1RC0RE_1LB0LD_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5200_06 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1RG_1LC0LE_1RB0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LF0RD_1RE1LG_1RC0RE_1LB0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5200_07 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE0LA_1RF1LC_1RG0RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5200_08 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE0LD_1RF0LD_1RA0RF_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5200_09 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE0LD_1RF1LC_1RG0RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5200_10 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE1RD_0RF0LD_0RA1LG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5200_11 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE1RD_1RF0LD_0RA1LG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5200_12 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_0RE0LF_1LF1RE_0LG1RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5200_13 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_1LE1RA_1LF1LC_1LG0LE_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LG0LD_1RE1LA_1RF1RC_1RG0RE_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_5200_14 : ~halts (TM_from_str "1RB0RC_1LA---_1RG1RD_1RE1RA_1LF0RA_0RC1LG_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
