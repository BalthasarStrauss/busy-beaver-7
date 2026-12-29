(* SBC7_5308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5308_00 : ~halts (TM_from_str "1RB0RC_1LC1LC_1RE1LD_0LB1RF_---0RF_0RD0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5308_01 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE0LD_1LC1RF_0RA0RG_1LC1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5308_02 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE0RB_1RA0RG_0LF1RG_1RC1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5308_03 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD1LC_1LF1RE_0RC1LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0LD1RC_1RF1LE_0LC1RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_04 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RE1LA_0LG0RA_1LF1RC_0LB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0LE1RA_0RG0LA_1RF1LC_0RB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_05 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RE1LD_1RE0LG_---0RF_1RA1RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5308_06 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RE1RD_0LE0LA_1LF1RA_0LG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0LE1LD_0RE0RA_1RF1LA_0RG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5308_07 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RE1RD_0LE0LA_1LF1RA_0LG0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0LE1LD_0RE0RA_1RF1LA_0RG0RF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5308_08 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_09 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_10 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_11 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_12 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5308_13 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5308_14 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1RG_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
