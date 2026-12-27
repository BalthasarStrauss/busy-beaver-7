(* BEC7_803.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 803) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_803_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1RA0LC_0RF1RE_1LA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1LA0RC_0LF1LE_1RA1RC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1LD1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1RD1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RA1LF_0RF1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LA1RF_0LF1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_0RF0RA_1LE1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_0LF0LA_1RE1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_05 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1LD_1LE1RA_1LF1RE_0RD0LF_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_---1RD_1RE1LA_1RF1LE_0LD0RF_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_803_06 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LA_1LE0RC_1RA0LF_0LE1LG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RA_1RE0LC_1LA0RF_0RE1RG_0LE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_803_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE0LB_0RC1LF_1LE0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE0RB_0LC1RF_1RE0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_803_08 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RG_0RF1LE_0LD0LE_0LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LG_0LF1RE_0RD0RE_0RG---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_803_09 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LA0RD_1LE1RD_1RD1LF_---1RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1RA0LD_1RE1LD_1LD1RF_---1LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_803_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_803_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_0LF1RG_0LG---_1RA0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_803_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LA1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF0LG_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB1LF_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_0LG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LG0LF_0RC1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_803_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LG0LF_1RF1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_803_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LB0LF_---1LG_0RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1RA0LF_---1LG_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0RE1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_803_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE---_1LC0LF_1LD1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1RE0LF_1LC0LG_1RF1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_803_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LB0LF_0LE1RA_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_803_24 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD---_1LE0RD_0LB1LF_1LE1RA_1RF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.
