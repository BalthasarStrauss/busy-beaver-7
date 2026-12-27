(* BEC7_512.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 512) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_512_00 : ~halts (TM_from_str "1RB1LG_1LC1RD_---1RD_1RE1LD_1RF0RE_0LG1LB_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_512_01 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RC_0RE0LE_0RF1RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LC_0LE0RE_0LF1LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_512_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RB_---1LE_1RA0LF_1RF0LC_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_512_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1RE1RB_0LF0LG_---0LG_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_512_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1RE1RB_1LF0LG_---1RC_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_512_05 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_512_06 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD0RC_0LE1LA_---1RF_0LD1LF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_512_07 : ~halts (TM_from_str "1RB1LG_1RC1RF_0LD0RE_1LB1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_0RD0LE_1RB1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_512_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG1LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_512_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_---1RG_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_---1LG_1LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_512_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---0LE_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---0RE_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_512_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1RA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1LA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_512_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0LC0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0RC0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_512_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0LC0RF_1RG---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0RC0LF_1LG---_0RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_512_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RC1LD_1RB0LD_0RA1RF_1LA0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LC1RD_1LB0RD_0LA1LF_1RA0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_512_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LE1LD_1RB0LD_0RB1RF_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1RE1RD_1LB0RD_0LB1LF_1LA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_512_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LC0LD_1RG1RF_1RE0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RC0RD_1LG1LF_1LE0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_512_17 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RG_1RF0LE_0LD1LC_---0LA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LG_1LF0RE_0RD1RC_---0RA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_512_18 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1LA_1LE0LD_0RA0LD_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1RA_1RE0RD_0LA0RD_1LC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=1 *)
Lemma bec7_512_19 : ~halts (TM_from_str "1RB1RB_1LC0LF_1RG1LD_1LE0RD_0RA0LB_---1RE_1RD1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_512_20 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD---_1LE1RG_1LF1RE_0RD0LF_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD---_1RE1LG_1RF1LE_0LD0RF_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_512_21 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LG_1LE1RA_1LC0RF_1RE1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0RG_1RE1LA_1RC0LF_1LE1LF_0RC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_512_22 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_0LD0LE_1RA1RG_1LE1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD---_0RD0RE_1LA1LG_1RE1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_512_23 : ~halts (TM_from_str "1RB1RC_0LC---_0RE0LD_0LC1LG_1RF0RA_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0LE0RD_0RC1RG_1LF0LA_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_512_24 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RD_1LE1RD_1LA0LE_1RG---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1LD_1RE1LD_1RA0RE_1LG---_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
