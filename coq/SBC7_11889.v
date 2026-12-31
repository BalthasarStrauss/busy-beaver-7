(* SBC7_11889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11889_00 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB1LD_1LE1LB_0RA1RC_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB1RD_1RE1RB_0LA1LC_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11889_01 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RC1LD_1LE0RA_0LC1LB_0RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LC1RD_1RE0LA_0RC1RB_0LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11889_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE1LD_1LB0RA_0LA---_0RA0RE_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LE1RD_1RB0LA_0RA---_0LA0LE_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11889_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE1LD_1LE0LB_0RA1LB_---1LD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LE1RD_1RE0RB_0LA1RB_---1RD_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11889_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0LB_0RD1LB_0RA0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0RB_0LD1RB_0LA0RE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11889_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0LF_0RD1LB_1LC0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0RF_0LD1RB_1RC0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11889_06 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0RA_0LC0LB_0RA1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0LA_0RC0RB_0LA1RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11889_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0RA_0LC0LB_0RA1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0LA_0RC0RB_0LA1LB_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11889_08 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0RA_0LC0LB_0RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0LA_0RC0RB_0LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11889_09 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0RA_0LC1LB_0RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0LA_0RC1RB_0LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11889_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RF1LD_1LE0RA_1LC0LB_0RA0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LF1RD_1RE0LA_1RC0RB_0LA0LD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11889_11 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1RD_1LE0LB_1RB1LD_0LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11889_12 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1RD_1LE0LB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11889_13 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1RD_1LE0LD_1RB1LD_0LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11889_14 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LE1LD_1LE---_1RF1LB_0RG0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0RE1RD_1RE---_1LF1RB_0LG0RE_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
