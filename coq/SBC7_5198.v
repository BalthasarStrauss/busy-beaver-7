(* SBC7_5198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5198_00 : ~halts (TM_from_str "1RB0RC_1LA---_0RG0LD_1LE0LC_1LF0RA_1RG0LD_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5198_01 : ~halts (TM_from_str "1RB0RC_1LA---_0RG0LD_1LE1RF_0LF0RC_1RG1RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5198_02 : ~halts (TM_from_str "1RB0RC_1LA---_0RG0LD_1LE1RF_0LF1LF_1RG1RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5198_03 : ~halts (TM_from_str "1RB0RC_1LA---_0RG0RD_0LE0RA_1RF0LF_0RG1LD_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5198_04 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LC_1RE1LG_0RF0RE_1RA1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5198_05 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LC_1RE1LG_1RF0RE_1RA0RD_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5198_06 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0LC_1RE1LG_1RF0RE_1RA1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_5198_07 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0RD_1LE0RG_1RA1LF_0LG1LD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1RD0LD_1RE0LG_1LA1RF_0RG1RD_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5198_08 : ~halts (TM_from_str "1RB0RC_1LA---_1LE0LD_1LC0RF_1RD0LF_0RD1RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5198_09 : ~halts (TM_from_str "1RB0RC_1LA---_1LE0RD_0LC1RF_1RD1LG_1LG0RA_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5198_10 : ~halts (TM_from_str "1RB0RC_1LA---_1LE0RD_1RE1LA_1LF0RG_1RC0LF_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5198_11 : ~halts (TM_from_str "1RB0RC_1LA---_1LE1RD_0RC0LE_0LF1RB_1RD1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1RE1LD_0LC0RE_0RF1LB_1LD1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5198_12 : ~halts (TM_from_str "1RB0RC_1LA---_1RA0RD_1LE1RA_1LF1LC_1LG0LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LA0LD_1RE1LA_1RF1RC_1RG0RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5198_13 : ~halts (TM_from_str "1RB0RC_1LA---_1RA0RD_1LE1RA_1LF1LC_1LG0LE_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LA0LD_1RE1LA_1RF1RC_1RG0RE_0LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5198_14 : ~halts (TM_from_str "1RB0RC_1LA---_1RA0RD_1LE1RA_1LF1LC_1LG0LE_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LA0LD_1RE1LA_1RF1RC_1RG0RE_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
