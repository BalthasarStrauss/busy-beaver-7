(* BEC7_870.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 870) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_00 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RC_0LE0LD_1RA0RC_---1RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LC_0RE0RD_1LA0LC_---1LG_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_870_01 : ~halts (TM_from_str "1RB0RC_1RC1LE_0LD0RA_0LF1LE_1LB1LC_1LG---_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_870_02 : ~halts (TM_from_str "1RB0RC_1RC1RB_0LD1RG_---1RE_1LF0LE_0RB1LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_0RD1LG_---1LE_1RF0RE_0LB1RE_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_870_03 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD1RG_---1LE_0LF0LE_0RA1RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD1LG_---1RE_0RF0RE_0LA1LC_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_870_04 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RF_1LE1RD_0RC0LE_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD1LF_1RE1LD_0LC0RE_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_05 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RA1LC_1RE1RD_1LF0RE_0LF0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LA1RC_1LE1LD_1RF0LE_0RF0RC_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_870_06 : ~halts (TM_from_str "1RB0RD_0RC1RD_1RD0LE_1LC0RA_0LE0LF_1LG---_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_1LD0RE_1RC0LA_0RE0RF_1RG---_1LA1RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;0;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_07 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF0RD_1LE1RD_1LA0LE_---1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF0LD_1RE1LD_1RA0RE_---1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_870_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE---_1LF0LB_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_870_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_870_10 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_0RG1LE_1RB0LE_1LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_0LG1RE_1LB0RE_1RF0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_870_11 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_0RG1LE_1RC0LE_0RC1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_0LG1RE_1LC0RE_0LC1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_870_12 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD1RF_0RG1LE_0LF0LE_0RA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD1LF_0LG1RE_0RF0RE_0LA1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_870_13 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD0LC_1RA1LC_1RF0RE_1LB1RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_14 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1LA0LE_1RF1LE_0RD0RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_870_15 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RC_1LA1LG_1LF1RE_0RC0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1LC_1RA1RG_1RF1LE_0LC0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_16 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RC_0RE1LG_1LF1RE_1LA0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LC_0LE1RG_1RF1LE_1RA0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_17 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RG_1RC---_1LF1RE_0LA0LF_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA0LG_1LC---_1RF1LE_0RA0RF_0RD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_18 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LC---_1LF1RE_0LG0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RC---_1RF1LE_0RG0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_870_19 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RE1LD_0LB1RG_1RF1LE_1RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_870_20 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1LD_0RE0LC_1RA1RA_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD1RD_0LE0RC_1LA1LA_1LD0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_870_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF---_0LG1RF_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF---_0RG1LF_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_870_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RF0LD_0RE0LD_1LB1RG_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LF0RD_0LE0RD_1RB1LG_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_870_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LC_0LG0RF_0RB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RC_0RG0LF_0LB0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_870_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0RF_1RA1RF_0RG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0LF_1LA1LF_0LG1RB_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
