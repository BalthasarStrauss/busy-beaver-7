(* SBC7_8227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8227_00 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LB_1LE1RB_0LF1LC_0LA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RB_1RE1LB_0RF1RC_0RA0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8227_01 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF---_0LA1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF---_0RA1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_02 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF---_0LA1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF---_0RA1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_03 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF0LB_0LA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF0RB_0RA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF0RA_0LA0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF0LA_0RA0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_05 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF0RA_0LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF0LA_0RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_06 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF0RA_0LA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF0LA_0RA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_07 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LE_1LE1RB_0LF0RD_0LA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RE_1RE1LB_0RF0LD_0RA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8227_08 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LF_1LE0RF_1LB0LE_0LA1RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RF_1RE0LF_1RB0RE_0RA1LB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_09 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LG_1LE1RB_0LF---_0LA1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RG_1RE1LB_0RF---_0RA1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8227_10 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LG_1LE1RB_0LF0LB_0LA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RG_1RE1LB_0RF0RB_0RA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_11 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LG_1LE1RB_0LF0RD_0LA1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RG_1RE1LB_0RF0LD_0RA1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8227_12 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0LG_1LE1RB_0RF---_0LA1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0RG_1RE1LB_0LF---_0RA1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8227_13 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0RB_1LE1RB_0LF---_0LA0LE_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0LB_1RE1LB_0RF---_0RA0RE_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8227_14 : ~halts (TM_from_str "1RB1LD_0RC1RG_0RD0RB_1LE1RB_0LF1LC_0LA0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_0LD0LB_1RE1LB_0RF1RC_0RA0RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
