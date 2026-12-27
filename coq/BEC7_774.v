(* BEC7_774.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 774) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_774_00 : ~halts (TM_from_str "1RB1LC_0LA1RB_1LA0RD_0RE1RC_1RF---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LB_1RA0LD_0LE1LC_1LF---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_01 : ~halts (TM_from_str "1RB1LC_0LB1LA_0RD1RG_1RF1RE_---0RC_1LB1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_0LD1LG_1LF1LE_---0LC_1RB1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_02 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RC1RD_0RG1LE_1LF0RE_0LF1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_1LC1LD_0LG1RE_1RF0LE_0RF1RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_774_03 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LD0LD_0RE0LC_1RF1RG_1RB0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RD0RD_0LE0RC_1LF1LG_1LB0LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_04 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RD0LC_0LA1LE_1RA0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1LD0RC_0RA1RE_1LA0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_774_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_1LF0RE_1RF0LG_---1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD0LC_1LB0RF_0LB---_1RA0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD0RC_1RB0LF_0RB---_1LA0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_774_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RC1LA_1LE0LE_1RF0LG_0RC---_0LE1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_774_08 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RD_1LE1RD_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LD_1RE1LD_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_774_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_---0LE_1RF1LE_1LE0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_774_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_0LF0LG_1RD1LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LA0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RC0LE_1LF0LG_1LB1LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LA0LF_0LA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_774_14 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LE0RA_0LF1RG_0RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_774_15 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LE1LD_1LB1LB_1LA1RG_1RA0RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_774_16 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_1RB0RD_---0LF_0LG0LE_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_774_17 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LG1RD_1LA1LD_0LD0LE_0RB0RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_774_18 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_0LA0RD_1LF---_1RC0LG_0LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_19 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_1LB1RD_1RE0RF_1RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_1RB1LD_1LE0LF_1LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_774_20 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LE0LD_1LB0LD_0RF0RG_1RG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RE0RD_1RB0RD_0LF0LG_1LG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_21 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_1RA0LC_1RB0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_1LA0RC_1LB0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_774_22 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LC1LD_0LE1RE_0LA1RF_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_774_23 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1RA_0LE---_1LF0LG_1LA0LE_0LF1RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat E B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_774_24 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RC_1LA0LD_0LF0RF_0RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LC_1RA0RD_0RF0LF_0LA1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
