(* BEC7_964.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 964) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_964_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1LF0RF_1RG1RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1RF0LF_1LG1LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_964_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RE1RF_1RC0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LE1LF_1LC0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_964_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0RD_1LE1RD_0LF0LE_1LA1RC_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RG0LD_1RE1LD_0RF0RE_1RA1LC_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_03 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1RB_0RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1LB_0LG0RA_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RA1RD_1RG0LB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_1LG0RB_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_964_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1LF1LE_0LC1LA_1RB1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_964_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RC_0LF1LE_0LA1LE_1LF0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_964_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0RE0LD_1LC1RF_0RB1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0LE0RD_1RC1LF_0LB1LG_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_964_09 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_0LE1LB_1LB1LF_1RC0LF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_0RE1RB_1RB1RF_1LC0RF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_964_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LE0LE_0LF1LC_1RB0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RE0RE_0RF1RC_1LB0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RE0LD_0LC1RF_1LE0RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LE0RD_0RC1LF_1RE0LB_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_964_12 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LG1LD_1LA1RG_1LF1RF_0RD---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RG1RD_1RA1LG_1RF1LF_0LD---_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_964_13 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD1LB_1RE1LA_1RF0RD_1LB---_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD1RB_1LE1RA_1LF0LD_1RB---_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_964_14 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RC1LD_0LE0RG_1LF---_1LA0LG_1LC0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_964_15 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RD_0RF---_1RG0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LD_0LF---_1LG0LE_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_964_16 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_1LB1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_964_17 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LF1RE_0RC0LD_1LE1LE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RF1LE_0LC0RD_1RE1RE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_964_18 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RC_1LE1RF_1LA---_1LA0RG_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LC_1RE1LF_1RA---_1RA0LG_0LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_19 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC0LD_1LF0RE_1RD---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC0RD_1RF0LE_1LD---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_20 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RF0RD_1RC1RE_0RC---_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1LF0LD_1LC1LE_0LC---_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_964_21 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD1LC_0RE---_1LA1LG_0RF1RE_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_22 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_964_23 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RC_0LD1LE_0LF0LA_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_964_24 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RG_1LB1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LG_1RB1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
