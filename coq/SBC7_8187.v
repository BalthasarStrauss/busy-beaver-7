(* SBC7_8187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_00 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_01 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_02 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LE_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RE_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_03 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LE_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RE_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_04 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_05 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_06 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF0LB_0LA1LE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF0RB_0RA1RE_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_8187_07 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1RE1RB_0LF1LF_0LA1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1LE1LB_0RF1RF_0RA1RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8187_08 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE0LG_0LF---_0LA0LE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE0RG_0RF---_0RA0RE_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8187_09 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE1RB_0LF---_0LA0LC_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE1LB_0RF---_0RA0RC_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8187_10 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE1RB_0LF---_0LA0LE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE1LB_0RF---_0RA0RE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8187_11 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE1RB_0LF---_0LA0LE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE1LB_0RF---_0RA0RE_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8187_12 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE1RB_0LF---_0LA0LE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE1LB_0RF---_0RA0RE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8187_13 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE1RB_0LF---_0LA0LE_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE1LB_0RF---_0RA0RE_0LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8187_14 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LG_1LE1RB_0LF---_0LA0LE_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RG_1RE1LB_0RF---_0RA0RE_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
