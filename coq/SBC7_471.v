(* SBC7_471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_471_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE1RE_0RF0RA_1LG0RD_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_471_01 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_1LE0LB_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_1RE0RB_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_471_02 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RA_1LE0LB_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LA_1RE0RB_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_471_03 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_1RE0LE_0RF0LG_1LG1LD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_471_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1RE1RE_1LF0RA_0LG0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_471_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_471_06 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1LG_1RE0LF_1RF0RA_1LD0LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_471_07 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_0RE0LG_1LF0RA_0LG1RD_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_471_08 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_1RE0LF_1LF0RA_0LG0LF_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_471_09 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_1RE0LF_1LF0RA_0LG0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_471_10 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_1RE1RE_1LF0RA_0LG0LF_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_471_11 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RA_1RE1RE_1LF0RA_0LG0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_471_12 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_0LE0RA_1RF1LE_1RC0LB_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_471_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_0LE1LB_1RC0LF_1LD0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_471_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_0LE1LB_1RC0LF_1LD0LF_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
