(* SBC7_11886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11886_00 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE0LD_1LE1LB_0RA1LB_0RG0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE0RD_1RE1RB_0LA1RB_0LG0LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11886_01 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE0LD_1LE1LB_0RA1LB_0RG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE0RD_1RE1RB_0LA1RB_0LG1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11886_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE0LD_1LE1RC_0RA1LB_0RG0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE0RD_1RE1LC_0LA1RB_0LG0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11886_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE0LD_1LE1RC_0RA1LB_0RG0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE0RD_1RE1LC_0LA1RB_0LG0LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11886_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE0LD_1LE1RC_0RA1LB_0RG1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE0RD_1RE1LC_0LA1RB_0LG1RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11886_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE0LD_1LE1RC_0RA1LB_0RG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE0RD_1RE1LC_0LA1RB_0LG1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11886_06 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE---_1RF1LB_0RA0LE_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE---_1LF1RB_0LA0RE_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11886_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE---_1RF1LB_0RA0LE_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE---_1LF1RB_0LA0RE_0LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11886_08 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE---_1RF1LB_0RA0LE_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE---_1LF1RB_0LA0RE_0LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11886_09 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE1LB_0RA1LB_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE1RB_0LA1RB_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11886_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE1LB_0RA1LB_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE1RB_0LA1RB_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11886_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE1LB_0RA1RC_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE1RB_0LA1LC_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11886_12 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE1LB_0RA1RC_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE1RB_0LA1LC_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11886_13 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA1LE_0RB0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11886_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
