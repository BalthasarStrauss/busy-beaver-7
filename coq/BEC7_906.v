(* BEC7_906.v — 15 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 906) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_906_00 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RF_0RF0LE_0LB1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LF_0LF0RE_0RB1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_906_01 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD---_0LD1LA_0RF1RF_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD---_0RD1RA_0LF1LF_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_906_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_1RA1LF_0LA---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_1LA1RF_0RA---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_906_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_1RF1RE_0RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_1LF1LE_0LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_906_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_0RB1RF_0LA1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_0LB1LF_0RA1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_906_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE---_1RA0LF_0RE1LC_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE---_1LA0RF_0LE1RC_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_906_06 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE0RG_1RA1RF_0RE0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LE0LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_906_07 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_906_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE1LC_---0RA_1RB0RA_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1LE1RC_---0LA_1LB0LA_0LE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_906_09 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RB_1LE0RC_1LF0RE_0LF1LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0LB_1RE0LC_1RF0LE_0RF1RG_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_906_10 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1LF_0LE0LD_1RE0RB_1RA1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1RF_0RE0RD_1LE0LB_1LA1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_906_11 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RC_1RA0RE_1LF1RE_0LD0LF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LC_1LA0LE_1RF1LE_0RD0RF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_906_12 : ~halts (TM_from_str "1RB1RG_1RC0RG_0RD---_0LD0LE_1LG1RF_1LD0RF_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0LD---_0RD0RE_1RG1LF_1RD0LF_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_906_13 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0RC_0LB1RA_1LG1RF_0LA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_906_14 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
