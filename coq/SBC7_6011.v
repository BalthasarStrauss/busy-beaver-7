(* SBC7_6011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6011_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1LA1RD_1RF0LF_1LC1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6011_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1LA1RD_1RF0LF_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6011_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1RA0LF_1RA1LA_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1LA0RF_1LA1RA_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6011_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1RA0LF_1RA1RD_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1LA0RF_1LA1LD_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6011_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1RA0LF_1RA1RE_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1LA0RF_1LA1LE_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6011_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1RA0LF_1RA1RG_1LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_1LA0RF_1LA1LG_1RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6011_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_0RA0LG_1RA0LF_1LE1LD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_0LA0RG_1LA0RF_1RE1RD_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=010 d1a=- *)
Lemma sbc7_6011_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_0RA0LG_1RA0LF_1LE1LD_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_0LA0RG_1LA0RF_1RE1RD_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011 d1=010 d1a=- *)
Lemma sbc7_6011_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_0RA0LG_1RA0LF_1LE1LD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_0LA0RG_1LA0RF_1RE1RD_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6011_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA0LG_1RA0LF_1LE1LD_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1LA0RG_1LA0RF_1RE1RD_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6011_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA0LG_1RA0LF_1LE1LD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1LA0RG_1LA0RF_1RE1RD_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6011_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA0LG_1RA0LF_1LE1LD_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1LA0RG_1LA0RF_1RE1RD_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6011_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1LE1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6011_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6011_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1RE1LC_0RF---_1RC1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
