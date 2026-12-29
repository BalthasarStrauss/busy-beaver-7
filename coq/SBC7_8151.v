(* SBC7_8151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_8151_00 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_1LA0LA_1RC0RF_1LA0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8151_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0LB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0RB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8151_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0LB_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0RB_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8151_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0LG_0LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0RG_0RA0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8151_04 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0RD_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0LD_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8151_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0RG_0LA0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0LG_0RA0RE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8151_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0RG_0LA0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0LG_0RA0RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8151_07 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF0RG_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF0LG_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8151_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF1LG_0LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF1RG_0RA0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8151_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LB_1LE1RB_0LF1RG_0LA0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RB_1RE1LB_0RF1LG_0RA0RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8151_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE0LG_0LF0RD_0LA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE0RG_0RF0LD_0RA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8151_11 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE0LG_0LF0RD_0LA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE0RG_0RF0LD_0RA1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8151_12 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LB_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RB_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8151_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8151_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LB_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RB_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
