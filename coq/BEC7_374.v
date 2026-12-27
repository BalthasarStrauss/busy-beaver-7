(* BEC7_374.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 374) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_374_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LA1LC_1RC1RA_1RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RA1RC_1LC1LA_1LC0LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_374_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1RE1LG_1LA1LE_0RB1RA_1RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_374_02 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1RC_1LA0RC_0LG1LD_1RD1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1LC_1RA0LC_0RG1RD_1LD1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_374_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_0LD1RG_1RE1RA_1LF0RA_1LA0LF_0RA---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_374_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1RA_1LE---_1LA1LG_0RB1RD_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_374_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RA_1LA1LE_1LD1LA_1RG1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LA_1RA1RE_1RD1RA_1LG1LB_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_374_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RC_1LA1RC_1LF0LA_---1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LC_1RA1LC_1RF0RA_---1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_374_07 : ~halts (TM_from_str "1RB0LE_0RC1LC_0LD1LC_1RE1LG_1RF0LF_1LC0RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_374_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RB1RA_1LA1LF_1LA1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_374_09 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RC_1LE0LD_1RF0RC_1LA0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LC_1RE0RD_1LF0LC_1RA0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_374_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LA_0LE1LD_1RF0LG_1RB1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_374_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA0RE_0LF0LF_1LA1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_374_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LF1LG_1RB1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_374_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LB_1RE1RG_---1LA_1LC0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_374_14 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LB0RE_1RE0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_374_15 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RE1LA_0LC0RD_1RD1LE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_374_16 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LC_1RB1LA_1RB0RE_1RB0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_374_17 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD1RA_1LA1RG_1LF1RE_1LB0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD1LA_1RA1LG_1RF1LE_1RB0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_374_18 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD---_1LE0RD_0LE1LA_0RG1RD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_0LD---_1RE0LD_0RE1RA_0LG1LD_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_374_19 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD1LD_1RE1RG_1LA0RB_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD1RD_1LE1LG_1RA0LB_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_374_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1RA_1LF---_1LA1LG_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_374_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD1LA_1RE1LD_0LC0RE_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_374_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE0LG_0RB1RE_1LA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_374_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC1RD_1RF1RE_0RB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LC1LD_1LF1LE_0LB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_374_24 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1RD_1RC0RE_1RD1LA_1LA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF1LD_1LC0LE_1LD1RA_1RA0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
