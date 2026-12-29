(* SBC7_7878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_00 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RG_0LF0LB_0LA0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LG_0RF0RB_0RA0RE_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_01 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RG_0LF0RA_0LA0LE_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LG_0RF0LA_0RA0RE_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_02 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RG_0LF1LB_0LA0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LG_0RF1RB_0RA0RE_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7878_03 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE1RG_1LF0RA_0LA1RC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE1LG_1RF0LA_0RA1LC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011000 d1=011001 d1a=- *)
Lemma sbc7_7878_04 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RA_1LE1RG_0LF1RD_0LA0LE_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LA_1RE1LG_0RF1LD_0RA0RE_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_05 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RB_1RE1RA_0LF0LF_1RB1LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_06 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_07 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RB_1RE1RF_0LF0LF_1RB1LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_08 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7878_09 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RD_1LE0RG_0LF---_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LD_1RE0LG_0RF---_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7878_10 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RD_1LE0RG_0LF---_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LD_1RE0LG_0RF---_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_11 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RD_1LE0RG_0LF---_0LA0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LD_1RE0LG_0RF---_0RA0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_12 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RD_1LE0RG_0LF---_0LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LD_1RE0LG_0RF---_0RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_13 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RD_1LE0RG_0LF1LF_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LD_1RE0LG_0RF1RF_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7878_14 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RD_1LE1RG_0LF---_0LA0LE_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LD_1RE1LG_0RF---_0RA0RE_0LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
