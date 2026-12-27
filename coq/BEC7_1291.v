(* BEC7_1291.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1291) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1291_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_0RF---_0RA1LG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_0LF---_0LA1RG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1291_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_1RF1RE_0RG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_1LF1LE_0LG1RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1291_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_0LE0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_0RE0LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1291_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1RG_1RA0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1LG_1LA0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1291_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LA1RF_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RA1LF_1LG0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1291_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RF_---0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LF_---0LG_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1291_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LC1LD_1RA1LB_0RB1RF_0LG1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RC1RD_1LA1RB_0LB1LF_0RG1LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1291_07 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RE1LD_1LA0LD_---0RF_0RG1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LE1RD_1RA0RD_---0LF_0LG1LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1291_08 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_0LD1LE_1LG1LB_0RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LF_0RD1RE_1RG1RB_0LC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1291_09 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RG_0LD1LE_1LF0RF_---1LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LG_0RD1RE_1RF0LF_---1RA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1291_10 : ~halts (TM_from_str "1RB1RB_1LC0RC_---0RD_1RA1LE_1RF0LE_1RG1RF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LC_---0LD_1LA1RE_1LF0RE_1LG1LF_1RD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1291_11 : ~halts (TM_from_str "1RB1RB_1RC1LF_0LD0RA_0LE1LD_0LF0LG_1LB0RC_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [1] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1291_12 : ~halts (TM_from_str "1RB1RB_1RC1RF_0LD0LF_0LE1LD_0RA0LD_0RB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_0RD0RF_0RE1RD_0LA0RD_0LB0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1291_13 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0RF1RE_1LC1RE_0RB1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0RC_0LF1LE_1RC1LE_0LB1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1291_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0RB_0LE1LG_1LF1LC_1LG---_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1291_15 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD0RG_0RA1LA_1LF0RE_0LF0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD0LG_0LA1RA_1RF0LE_0RF0RD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1291_16 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RE1RF_1LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LE1LF_1RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1291_17 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=10 *)
Lemma bec7_1291_18 : ~halts (TM_from_str "1RB1RD_0RC1LD_0LD0RB_0LE0LF_1RA1LC_0LG1LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B C [0] [0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1291_19 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RG1LE_1LB1RF_1RE0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LG1RE_1RB1LF_1LE0LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1291_20 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1LC_1RF---_0RG0RF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1RC_1LF---_0LG0LF_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1291_21 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD0RB_1RF0LE_0LD1LC_1LC1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD0LB_1LF0RE_0RD1RC_1RC1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1291_22 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1291_23 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0LG0LF_---1LD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1291_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
