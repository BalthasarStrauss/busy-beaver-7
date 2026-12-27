(* BEC7_1457.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1457) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1457_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LF_0RF1LF_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RF_0LF1RF_1LB0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1LE_1RF0RB_0RA1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1RE_1LF0LB_0LA1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1457_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RB_1RD1RF_1LA---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LB_1LD1LF_1RA---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LD1RC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1457_04 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RG_1LE0RC_0RA0LF_0LE1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LG_1RE0LC_0LA0RF_0RE1RD_1LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1457_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0RE0LD_1RF1RA_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LB_0LE0RD_1LF1LA_1RG---_1LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1457_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE1RD_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LG_0LE1LD_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1457_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RE_0LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LE_0RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1457_08 : ~halts (TM_from_str "1RB1LA_0LB1RC_0RD0RF_1LE1RD_1LA0LE_1LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0LD0LF_1RE1LD_1RA0RE_1RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1457_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE1LA_1LF0LE_1LG0LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF1LG_1LA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1457_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RE_1LF0LE_1RA1LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1457_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LA_1LF0LG_1RC0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0RE---_0LF1LE_1LG0LD_1RA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LA0LF_1LE1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG1LD_0LE---_1LF1LC_1RA0RC_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1457_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LF1RD_1LE0LG_1RA0LF_0RE1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RC1LB_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RE0RC_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RE1RA_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA1LF_1LG0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1457_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF1LG_1RD---_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1457_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF0LD_1LE1LB_1RA0LF_0RE1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1457_23 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LC1LA_1RE0RG_0RF---_1LC0RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RC1RA_1LE0LG_0LF---_1RC0LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1457_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE---_0LF1RE_1LA0LG_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
