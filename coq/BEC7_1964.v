(* BEC7_1964.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1964) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1964_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RB0RA_1LF1RG_0LA0LC_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1964_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_---0RD_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_0RD1RC_1LA0RG_0LB1LF_1LB---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_0LD1LC_1RA0LG_0RB1RF_1RB---_1LD1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1964_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_0LB0RD_1RG0LF_1LE---_0LG1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD---_1LD1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD---_1RD1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1964_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RC_1LE0LD_1RF1LE_0RA0RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LC_1RE0RD_1LF1RE_0LA0LG_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1964_06 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RE0LD_1RA0LC_0RF1RC_1LA1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_0LE0RD_1LA0RC_0LF1LC_1RA1LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1964_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0RD_1LA0RD_0LG1LF_1LG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1964_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RC_1LA0RC_0LA1LD_1RG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD1LC_1RA0LC_0RA1RD_1LG1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1964_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0LA_1LA0RC_0LA1LF_---0LG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0RA_1RA0LC_0RA1RF_---0RG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1964_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RB_1LE1RC_1LA0LE_0RG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LB_1RE1LC_1RA0RE_0LG---_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE0LF_1LA1LF_0RD1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1964_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LG_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1964_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE1LF_1LF1LA_0LA1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1964_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_---1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA1RD_---1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1964_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1RE0RC_0LF---_0RA1LF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1LE0LC_0RF---_0LA1RF_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_16 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA0LD_1LE0RA_1LC---_1LA0LF_0RB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_17 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_1LE1LB_1RF---_1LA0LF_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1964_18 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_1LE1LA_0LB---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1964_19 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RF0LD_0LE0RD_1RC---_0LG0RB_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1964_20 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_1RE0RG_0RF0RG_1LF0LA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LB_1LE0LG_0LF0LG_1RF0RA_0RB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_21 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1LC_0LE0RD_0LA1RE_1RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1964_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_1RE1RG_1LA0RD_0LA1LE_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_1LE1LG_1RA0LD_0RA1RE_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1964_23 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0LD_0LC1RB_1RE1RF_1RA0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0RD_0RC1LB_1LE1LF_1LA0LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1964_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_1RE1LD_0LC0RE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
