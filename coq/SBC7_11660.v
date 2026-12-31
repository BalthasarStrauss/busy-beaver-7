(* SBC7_11660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11660_00 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LF_1RE0RG_1LF0RA_0LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11660_01 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0RF_0LA0LE_1LD1LD_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11660_02 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0RF_1LA0LE_1LD1LD_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11660_03 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0RF_1LA0LE_1RE1LD_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11660_04 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1RD_1RE0RG_1LF0RC_0LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11660_05 : ~halts (TM_from_str "1RB1RE_0RC0RD_0RD1LF_0LE1RA_0LF1RG_1RC1LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11660_06 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0LE_1RC0RF_1LC1LC_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11660_07 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0LE_1RC0RF_1RE1LC_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11660_08 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0RG_---0LF_0LC1LD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0LG_---0RF_0RC1RD_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11660_09 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0RG_---0LF_0LC1LD_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0LG_---0RF_0RC1RD_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11660_10 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0RG_---0LF_0LC1LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0LG_---0RF_0RC1RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11660_11 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC0RG_---0LF_0LC1LD_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC0LG_---0RF_0RC1RD_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11660_12 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RE_1LC1RG_---0LF_0LC1LD_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA0LE_1RC1LG_---0RF_0RC1RD_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11660_13 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RF_1LC0RA_1LC0LE_0RG0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11660_14 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA0RG_1LC0RA_0LF0LE_0RD1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.
