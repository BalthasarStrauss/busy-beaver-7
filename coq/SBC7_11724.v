(* SBC7_11724.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11724) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11724_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RA---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LA---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11724_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RE---_0LB1LF_1LG0LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LE---_0RB1RF_1RG0RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11724_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RE---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LE---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11724_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1RA---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_1LA---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11724_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1RE---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_1LE---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11724_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1RE---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_1LE---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11724_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1RD_0LE1LE_0LB0LF_1LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1LD_0RE1RE_0RB0RF_1RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_11724_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RA1LF_0LC0RB_1RA1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_11724_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RA1LF_1LC0RB_1RA1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11724_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_0RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11724_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_0RG1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11724_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_0RG1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11724_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_0RG1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11724_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_1RG1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11724_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LC0RF_1RG1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
