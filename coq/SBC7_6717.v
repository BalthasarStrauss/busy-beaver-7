(* SBC7_6717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6717_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_0LE0LC_1LF0RG_1LG---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_0RE0RC_1RF0LG_1RG---_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6717_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RE1LB_1RF1RA_0LE0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6717_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RE1LB_1RF1RA_0RA0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6717_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RE1LB_1RF1RA_1LC0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6717_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RE1LB_1RF1RA_1LF0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6717_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RE1LB_1RF1RA_1RB0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6717_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1LA0LE_0LC1LF_0RB---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_1RA0RE_0RC1RF_0LB---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6717_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1LA0LF_---0RF_0LC0LC_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_1RA0RF_---0LF_0RC0RC_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6717_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1LA0LF_---0RF_0LC1LD_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_1RA0RF_---0LF_0RC1RD_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6717_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1LA0LF_---0RF_0LC1RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_1RA0RF_---0LF_0RC1LG_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6717_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1RB0LF_1RA0RC_0LC1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_1LB0RF_1LA0LC_0RC1RB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_6717_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LD_0LE0LC_1RA1RF_1LD---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6717_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1RC_1RF0LE_0RF0RC_0LC0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6717_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_0RC1LC_1RF1RA_0LE1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6717_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_0RC1LC_1RF1RA_1RB1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
