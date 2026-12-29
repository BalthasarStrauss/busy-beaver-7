(* SBC7_8152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_00 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LB_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RB_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LB_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RB_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LG_0LA0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RG_0RA0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8152_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0LG_0LA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0RG_0RA1RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_04 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0RD_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0LD_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0RD_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0LD_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0RD_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0LD_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_07 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LE_1LE1RB_0LF0RG_0LA0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RE_1RE1LB_0RF0LG_0RA0RC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_8152_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LA0RE_0LA0RF_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RA0LE_0RA0LF_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_8152_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LE1RB_0LF0LB_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RE1LB_0RF0RB_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8152_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LE1RB_0LF0LG_0LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RE1LB_0RF0RG_0RA0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_8152_11 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LE1RB_0LF0RD_0LA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RE1LB_0RF0LD_0RA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_8152_12 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LE1RB_0LF0RD_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RE1LB_0RF0LD_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LE1RB_0LF0RD_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RE1LB_0RF0LD_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8152_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LG_1LE1RB_0RF0LB_0LA1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RG_1RE1LB_0LF0RB_0RA1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
