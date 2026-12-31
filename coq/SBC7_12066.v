(* SBC7_12066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12066_00 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LC_0LE0RA_1RA1LC_---0RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12066_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LD_0LE1LF_1LA---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_12066_02 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LD_0LE1LF_1LF---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12066_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LD_0LE1LF_1RA---_1RA0RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12066_04 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LD_0LE1LF_1RA---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_12066_05 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LD_1LE1LF_1RC---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12066_06 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD1LC_0LF1LE_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12066_07 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD1LC_0RA1LE_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12066_08 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RE0LD_1RE1LG_1RB0RA_---0RD_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12066_09 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RE1LD_0LC1LD_0RA0LC_0RG1RE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12066_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE0LG_1RF0LB_0RD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE0RG_1LF0RB_0LD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12066_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE0LG_1RF0LB_0RD0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE0RG_1LF0RB_0LD0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12066_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE0LG_1RF0LB_1RF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE0RG_1LF0RB_1LF0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12066_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE0LG_1RF0LB_1RF0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE0RG_1LF0RB_1LF0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12066_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE1LF_0RD0LB_1RG0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE1RF_0LD0RB_1LG0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
