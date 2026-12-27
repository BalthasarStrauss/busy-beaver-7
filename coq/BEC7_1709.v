(* BEC7_1709.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1709) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1709_00 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD---_1RG0LE_0LG1LA_1LE0LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1709_01 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RC_0LE0RE_---1LA_0LG1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_02 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RE_1LE0RD_0LE0LA_---1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0LE_1RE0LD_0RE0RA_---1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_03 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LB_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1709_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LG_1LE---_1RA0LF_0RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1709_05 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE1RA_1LF1LA_---1LC_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1709_06 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=01 d1=01 *)
Lemma bec7_1709_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_1LB1RC_0RA0RF_---1RA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_1RB1LC_0LA0LF_---1LA_1LG0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_08 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1709_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1RE_0LG1LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1709_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LA---_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1709_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_1LF1RE_1RB1LE_0RF0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1709_12 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_13 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RD_0RE1RD_0RF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LD_0LE1LD_0LF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_14 : ~halts (TM_from_str "1RB1RA_0LB0RC_1RD---_1LE1RD_0LF0LE_1RG1LF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RB0LC_1LD---_1RE1LD_0RF0RE_1LG1RF_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_15 : ~halts (TM_from_str "1RB1RA_1LB1RC_0LE0LD_---1LC_1LF1LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1709_16 : ~halts (TM_from_str "1RB1RA_1LC---_0RE1LD_0LC0LD_1LF0RE_0RG1RE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0LE1RD_0RC0RD_1RF0LE_0LG1LE_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=10 *)
Lemma bec7_1709_17 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LE1LD_0RD1LB_1LF1LC_0RA---_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [0] [1] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RD_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1709_19 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LB_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1709_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1709_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LF1LD_1RE0LD_1LC1RF_1LA1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0RF1RD_1LE0RD_1RC1LF_1RA1RG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1709_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RE1LD_1RB0LD_0RB1RF_1LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LE1RD_1LB0RD_0LB1LF_1RA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1709_23 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LC0LD_1RE1LD_0RA1RF_0LA0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RC0RD_1LE1RD_0LA1LF_0RA0LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1709_24 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1LE0LD_1RF1LB_0RA1RE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1RE0RD_1LF1RB_0LA1LE_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
