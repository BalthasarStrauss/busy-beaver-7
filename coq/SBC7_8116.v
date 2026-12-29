(* SBC7_8116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_8116_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE0RF_1LF---_0LA1RB_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE0LF_1RF---_0RA1LB_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_01 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_0LF---_0LA0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_0RF---_0RA0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_0LF0LB_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_0RF0RB_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_0LF0RD_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_0RF0LD_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_0LF0RE_0LA0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_0RF0LE_0RA0RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_0LF0RE_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_0RF0LE_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_0LF1LB_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_0RF1RB_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_8116_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_1LF---_0LA0LE_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_1RF---_0RA0RE_1RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_8116_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_1LF---_0LA0LE_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_1RF---_0RA0RE_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_8116_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RD_1LE1RB_1LF---_0LA0LE_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LD_1RE1LB_1RF---_0RA0RE_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_10 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RF_1LE1RE_0LA0LA_1LC1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_11 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RF_1LE1RE_0LA0LA_1LF1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_12 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RF_1LE1RE_0LA0LA_1RE1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_13 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RF_1LE1RE_0LA0LD_1LC1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8116_14 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RF_1LE1RE_0LA0LD_1LD1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
