(* SBC7_7126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1LF_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1RF_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1LF_0LC0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1RF_0RC0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1LF_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1RF_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1LG_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1RG_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1LG_0LC0RD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1RG_0RC0LD_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1LG_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1RG_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1RB_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1LB_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1RB_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1LB_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG0LD_0RE---_0LF1RF_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG0RD_0LE---_0RF1LF_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_7126_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0LE---_1LF0LE_0LB0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0RE---_1RF0RE_0RB0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_7126_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0LE---_1LF1LE_0LB0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0RE---_1RF1RE_0RB0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0RE---_0LF0LD_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0LE---_0RF0RD_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0RE---_0LF0LD_0LC0RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0LE---_0RF0RD_0RC0LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0RE---_0LF0LF_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0LE---_0RF0RF_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7126_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LG1LD_0RE---_1RG0LF_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_1RG1RD_0LE---_1LG0RF_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
