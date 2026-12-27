(* BEC7_1587.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1587) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_1587_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF1RD_1RC1LE_1LD0LE_1RA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF1LD_1LC1RE_1RD0RE_1LA0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1587_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1RD1LC_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1LD1RC_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB0RE_1RF1LE_---0RA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB0LE_1LF1RE_---0LA_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_1RA1RF_0RA1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_1LA1LF_0LA1RC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LE_0RE1RF_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RE_0LE1LF_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_0LD1RE_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_0RD1LE_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1587_06 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LF0LD_0RE1LE_0LC---_1RG1LC_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1587_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD1LE_1LB0LC_1LF1RA_0LG---_0RA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1587_08 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0RB_1RE1LC_1LF0LA_1LA0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1587_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LA_1LE1RD_0RC0LE_1LF1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RA_1RE1LD_0LC0RE_1RF1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_0RE0LD_1LC1RF_1RA0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_0LE0RD_1RC1LF_1LA0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1587_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_1RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_1LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1587_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE---_1LF0RE_0LF1LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE---_1RF0LE_0RF1RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_1587_13 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD0LE_0RE1LF_1LE0RD_0LG---_0LA1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat G D D (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1587_14 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1LD1RE_0RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1RD1LE_0LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1587_15 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0RD_0RE1RG_1LF1RE_0LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0LD_0LE1LG_1RF1LE_0RA0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1587_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1LE1LA_0LF1RC_1LG---_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG0LD_1RE---_0LF1LA_1LB1LC_0RE1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_18 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF0LG_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_19 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE1RF_1LC0LG_0LC1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_20 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LA0LF_1LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1587_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LC0LE_1LF0LG_1RG---_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RC---_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1587_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LF1LG_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1587_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RF1RD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
