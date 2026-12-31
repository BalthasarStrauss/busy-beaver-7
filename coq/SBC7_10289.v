(* SBC7_10289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_00 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_01 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_02 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_03 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_04 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_05 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_06 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_07 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_08 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_09 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_10 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_11 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RE_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=011011 *)
Lemma sbc7_10289_12 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RG_1LE---_1LF0LE_0LA1RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LG_1RE---_1RF0RE_0RA1LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10289_13 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RG_1LE1LA_0LF---_0LA0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LG_1RE1RA_0RF---_0RA0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10289_14 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD0RG_1LE1RB_0LF---_0LA0LE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD0LG_1RE1LB_0RF---_0RA0RE_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
