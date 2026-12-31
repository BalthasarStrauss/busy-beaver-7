(* SBC7_8480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8480_00 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC1RD_1LF1LG_0LC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RA0LD_1LC1LD_1RF1RG_0RC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8480_01 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LD1RD_0RE0LG_1LF0RF_0LA0RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RD1LD_0LE0RG_1RF0LF_0RA0LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_8480_02 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1LD_0LB0RB_1RE0LB_0RG---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_8480_03 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1LD_1RA0RB_1RE0LB_0RG---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_8480_04 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1LD_1RD0RB_1RE0LB_0RG---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_05 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_06 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_07 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_08 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_09 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_10 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_12 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8480_14 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
