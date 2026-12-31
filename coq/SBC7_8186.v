(* SBC7_8186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8186_00 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LD_1LE1RB_0LF1RC_0LA0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RD_1RE1LB_0RF1LC_0RA0RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_01 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE0LG_0LF---_0LA0LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE0RG_0RF---_0RA0RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_02 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE0LG_0LF---_0LA0LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE0RG_0RF---_0RA0RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_03 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE0LG_0LF---_0LA1LE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE0RG_0RF---_0RA1RE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_04 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_05 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_06 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LC_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RC_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_07 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LC_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RC_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_08 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LC_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RC_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_09 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_10 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_11 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RG_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8186_12 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0LG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0RG_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8186_13 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA0RG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA0LG_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8186_14 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD0LE_1LE1RB_0LF---_0LA1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD0RE_1RE1LB_0RF---_0RA1RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
