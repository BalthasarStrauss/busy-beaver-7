(* BEC7_1639.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1639) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1639_00 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RD_1LE0RA_1LF1RE_0RG0LF_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LD_1RE0LA_1RF1LE_0LG0RF_0RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1639_01 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LD0LC_0LE0RE_1RF0LG_1RG---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1RD0RC_0RE0LE_1LF0RG_1LG---_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1639_02 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RD_1LE1RD_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RA0LD_1RE1LD_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_1639_03 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_1LE0RF_0LE0LA_0RG0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_1RE0LF_0RE0RA_0LG0RG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1639_04 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RF_1LA1LD_1LB0LE_0RC0RG_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1639_05 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LA0RC_0LD1LE_1LG1LF_0LB---_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1639_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LD0LE_---1LF_1LG0LF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1639_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LG_1LA0LF_0LD1LD_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1639_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0LG_---1RD_1RC1RF_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD0LF_1LA0RG_---1LD_1LC1LF_0RD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1639_09 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1LD_1RA1RG_0RF0RG_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC1RD_1LA1LG_0LF0LG_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1639_10 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RE1LD_0LC0LF_1RB1LE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1639_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RA0RG_0RF0RG_0LD1RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LA0LG_0LF0LG_0RD1LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1639_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1639_13 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_1RA0RD_1RA1LF_0LG0LE_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1639_14 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA1LD_0LB0RC_1RF---_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RD_0LA1RD_0RB0LC_1LF---_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1639_15 : ~halts (TM_from_str "1RB1RE_1LC0RB_0RA1LD_1RA1LF_0LD1LE_1LG1RE_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1639_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1RF_0LG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1LF_0RG1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1639_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1LC_0RF0RG_0LC0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1RC_0LF0LG_0RC0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1639_18 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RA0RF_0RD0RE_0RB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_1LA0LF_0LD0LE_0LB0RB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1639_19 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_1LE0LD_0RF0RG_1RA1RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LC_1RE0RD_0LF0LG_1LA1LE_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1639_20 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_1LE0LD_0RF0RG_1RC1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LC_1RE0RD_0LF0LG_1LC1RG_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1639_21 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD1RC_1RE---_1LF0RG_0LF1LB_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD1LC_1LE---_1RF0LG_0RF1RB_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1639_22 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RF_0LD0LA_1LD0RE_1LA0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LF_0RD0RA_1RD0LE_1RA0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1639_23 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE1RD_0RC---_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE1LD_0LC---_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1639_24 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE1RG_1LC1RE_1LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE1LG_1RC1LE_1RC0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
