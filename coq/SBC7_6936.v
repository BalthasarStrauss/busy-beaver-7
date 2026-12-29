(* SBC7_6936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6936_00 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1LE_1RF1RC_0RD0LC_0RF0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6936_01 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LA_1LE---_1RG1LB_1LG1RC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_02 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LC1RB_0LB1LE_0LD0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_03 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LC1RB_0LB1LE_0LG0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_04 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LC1RB_0LB1LE_1RC0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_05 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LE1RB_0LB1LE_0LD0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_06 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LE1RB_0LB1LE_0LG0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_07 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_0LE1RB_0LB1LE_1RC0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_08 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_1LC1RB_0LB1LE_0LD0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_1LC1RB_0LB1LE_0LG0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6936_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0LE_1LC1RB_0LB1LE_1RC0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6936_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0RA_0LE0LE_1RB1LE_0RD0LD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6936_12 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0RA_0LE0LE_1RB1LE_1RB0LD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=100 d1a=- *)
Lemma sbc7_6936_13 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD---_0LB1LE_1LG1LF_0RA0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD---_0RB1RE_1RG1RF_0LA0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=100 d1a=- *)
Lemma sbc7_6936_14 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD---_0LB1LE_1LG1LF_1RA0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD---_0RB1RE_1RG1RF_1LA0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
