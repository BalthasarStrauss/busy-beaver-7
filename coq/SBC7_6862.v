(* SBC7_6862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6862_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_0LE1LD_1RB1LB_1RC0LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6862_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_0LE1LD_1RF1LB_1RC0LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6862_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_0RE---_0LE1LB_0LC1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_6862_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_1RE0LF_1LB0RE_1LE0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD1LA_1LE0RF_1RB0LE_1RE0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6862_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RG_1RE---_1RF1RA_0LC1LF_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6862_05 : ~halts (TM_from_str "1RB0RG_1RC0LG_0LD---_1LF0LE_0LA1LD_1RA1RF_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6862_06 : ~halts (TM_from_str "1RB0RG_1RC0LG_0LD---_1LF0LE_1LA1LD_1RA1RF_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_6862_07 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD---_1RF0LE_1LF0LB_1LG0RF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_6862_08 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RA_1LG1LE_---0LF_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0LA_1RG1RE_---0RF_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6862_09 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1LC_1RE0LE_---1RF_1RG1RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6862_10 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LD_0RE0LD_1LF1RA_0LC---_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6862_11 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LD_0RE1RF_1LF1RA_0LC---_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6862_12 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6862_13 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6862_14 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
