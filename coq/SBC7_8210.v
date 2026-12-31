(* SBC7_8210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8210_00 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LB_1LE1RB_0LF1RG_0LA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RB_1RE1LB_0RF1LG_0RA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_01 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE0LG_0LF0LB_0LA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE0RG_0RF0RB_0RA1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_02 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE0LG_0LF0RD_0LA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE0RG_0RF0LD_0RA1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF---_0LA0LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF---_0RA0RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF---_0LA0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF---_0RA0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8210_05 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF---_0LA1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF---_0RA1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF---_0LA1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF---_0RA1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF0LG_0LA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF0RG_0RA1RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_08 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF0RG_0LA1LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF0LG_0RA1RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_09 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LE1RB_0LF0RG_0LA1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RE1LB_0RF0LG_0RA1RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_10 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LG_1LE1RB_0LF---_0LA1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RG_1RE1LB_0RF---_0RA1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8210_11 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LG_1LE1RB_0LF---_0LA1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RG_1RE1LB_0RF---_0RA1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_8210_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0RD_1LE0RF_1LF0LE_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0LD_1RE0LF_1RF0RE_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8210_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0RD_1LE1LG_0LF0RA_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0LD_1RE1RG_0RF0LA_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8210_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0RD_1LE1RB_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0LD_1RE1LB_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
