(* SBC7_12542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12542_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD1RE_1RF1LC_---1LD_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12542_01 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD0LE_1LE0RF_1LB0RG_---0LE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_12542_02 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD0RC_0RE0LF_1LA1RA_0LB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12542_03 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD0RF_0LE0RC_1LB---_0RA0LG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12542_04 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0LF_1LF0RE_---0LF_1LB0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12542_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RA_---1LE_1RF0LG_1LG1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB0LA_---1RE_1LF0RG_1RG1LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12542_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RF_0LC0RE_1LC0LB_0RA0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12542_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RF_0LC0RE_1LF0LB_0RA0RC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12542_08 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RF_0LC0RE_1LF0LB_0RA0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12542_09 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RG_1LE1RE_0RF0LD_---0LC_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12542_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1LG_1LF0RE_---0LF_1LB0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12542_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1RD_0LF0RE_---0LC_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12542_12 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0LF0RE_0RA0LC_1RE0RG_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12542_13 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0LF0RE_0RA0LC_1RE1LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12542_14 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0LF0RE_0RA0LC_1RE1LD_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
