(* BEC7_914.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 914) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_914_00 : ~halts (TM_from_str "1RB0RA_1RC0LC_0LD0RG_1LE0RC_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_914_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_0LG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_914_02 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD---_1RF1LE_0LE1LD_1RG0RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RE_1RD---_1LF1RE_0RE1RD_1LG0LF_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_914_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD1LC_1RE0LE_1RA1LF_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_914_04 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD---_1RE1RE_1LF1RB_0RE1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD---_1LE1LE_1RF1LB_0LE1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B G G (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_914_05 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1RG_1RF1LE_0LE0LC_---0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD1LG_1LF1RE_0RE0RC_---0RG_0LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_914_06 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LD_1RA1LC_0LG1LF_0LE0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_914_07 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB1RA_0RC1LE_1RF---_1LD1LG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_914_08 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD0RA_1LB0LE_0LD1LF_0LG---_1RE1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_914_09 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0RA_0LE---_0LF0LB_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_914_10 : ~halts (TM_from_str "1RB0RB_1RC0RG_0RD1RC_0LE---_0RF0LE_1LG1RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_0LD1LC_0RE---_0LF0RE_1RG1LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_914_11 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD0RG_1LE0RD_0LE0LF_1RA1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD0LG_1RE0LD_0RE0RF_1LA1RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_914_12 : ~halts (TM_from_str "1RB0RC_0LB1LC_0RD1RA_0RG1RE_1LF---_1LA1LE_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1RC_0LD1LA_0LG1LE_1RF---_1RA1RE_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_914_13 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RG_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LG_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_914_14 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1RG_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1LG_0RA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_914_15 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD1LA_1RE1LD_1RF0RE_0RG---_0LB1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_914_16 : ~halts (TM_from_str "1RB0RC_1LC0LF_1LF0RD_---0RE_1LB1RG_0LA0LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1RF0LD_---0LE_1RB1LG_0RA0RB_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_914_17 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RG0LD_0RE0RD_1LF1RD_0LB1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LG0RD_0LE0LD_1RF1LD_0RB1LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B C [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_914_18 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RA1RD_1RA0LE_1LD1LE_1LG0RB_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_914_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LD0LC_0RE1LF_0RF---_1LC1RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0RD0RC_0LE1RF_0LF---_1RC1LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_914_20 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_0LD1LE_1RE1RA_0RC1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_0RD1RE_1LE1LA_0LC1RB_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_914_21 : ~halts (TM_from_str "1RB0RD_0LC---_1RA1LC_0RE1RD_1RF1RG_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LA1RC_0LE1LD_1LF1LG_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_914_22 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RA1LC_0RE1RD_1RF1RG_1LB1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LA1RC_0LE1LD_1LF1LG_1RB1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_914_23 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD1LC_0RA1LA_1RA0LF_1LE1LG_---0LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_914_24 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD1RG_1LE1RD_1LA0LE_0LA1LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD1LG_1RE1LD_1RA0RE_0RA1RC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
