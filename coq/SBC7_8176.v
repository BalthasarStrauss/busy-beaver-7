(* SBC7_8176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8176_00 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD0RD_0LE0LE_1RA0LB_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RD0LD_0RE0RE_1LA0RB_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8176_01 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD0RD_0LE0LE_1RA1LB_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RD0LD_0RE0RE_1LA1RB_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_02 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD0RD_0LE1LB_1RB1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RD0LD_0RE1RB_1LB1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_03 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD0RD_0LE1LB_1RG1LA_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RD0LD_0RE1RB_1LG1RA_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8176_04 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD0RE_0RC0LA_1LA1RE_1LC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_1RD0LE_0LC0RA_1RA1LE_1RC1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_05 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1LE_0LA1RF_0RE1RA_---0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_06 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RA_0LE1RF_1RB1LD_---0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_07 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RA_0RE1RF_0LA1LE_---0RG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_08 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0LB_0RF0RG_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_09 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0LF_0RD1RB_0RG---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_10 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0LF_0RD1RD_0RG---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8176_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RB_0RD0LA_1RF0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_12 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RB_0RD0LA_1RF1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_13 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RB_0RD0LG_0RE---_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8176_14 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RB_0RD0LG_0RE---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
