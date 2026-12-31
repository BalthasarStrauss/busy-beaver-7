(* SBC7_10419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10419_00 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1LE_1LE1RF_0LB1RE_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10419_01 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10419_02 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10419_03 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10419_04 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10419_05 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA0RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10419_06 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB0RC_1RA---_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10419_07 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB0RC_1RA---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10419_08 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA---_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10419_09 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RF_1LE1RG_0LB0RC_0LB---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10419_10 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RF0LE_1LB1LF_0RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_10419_11 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RF0LE_1LB1RF_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10419_12 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RG0LE_1LB0LF_1LD---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10419_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RA---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10419_14 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RF_1LE0LD_0LF0LA_1RB1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LF_1RE0RD_0RF0RA_1LB1RF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
