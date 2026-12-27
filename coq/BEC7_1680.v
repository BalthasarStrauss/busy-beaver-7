(* BEC7_1680.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1680) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1680_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LF0LD_1LE1LB_0RB1RA_1LG1LF_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1680_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0RB0RD_0LF1LG_1RD1LB_1LA0LD") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C F (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_03 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RF_1LE1RD_1LF0LE_0RC0RB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LF_1RE1LD_1RF0RE_0LC0LB_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RC_0LD1LE_1RF0LE_0RG1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LC_0RD1RE_1LF0RE_0LG1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1680_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0LD_0RA1LC_0RG0RA_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0RD_0LA1RC_0LG0LA_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1680_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RF_0LE0LD_1RA1LC_1RE1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LF_0RE0RD_1LA1RC_1LE1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1680_07 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LC_0LB0RD_0LF1LC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1680_08 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_1LE1RD_0RB0LE_1RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_1RE1LD_0LB0RE_1LE0RG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_09 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RG1RF_1RA1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LG1LF_1LA1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1680_10 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LG---_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1680_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1LF0RE_1RD0LA_0RB0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1RF0LE_1LD0RA_0LB0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1680_12 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1LA0RE_0RD1RA_1LC0LG_1LG1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_13 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_0RE1RF_1RD1LE_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_0LE1LF_1LD1RE_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1680_14 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LE0RF_0LB0RB_1RG1RE_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_1RE0LF_0RB0LB_1LG1LE_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_15 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_1LE0RG_1RE0LF_0LE0RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_1RE0LG_1LE0RF_0RE0LG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1680_16 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_0LF1LE_1LG0LD_1LA0RF_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_17 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1LB_1LE0RD_0RF0RA_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LD1RB_1RE0LD_0LF0LA_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1680_18 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC0RD_0RB0LF_0LE1LC_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC0LD_0LB0RF_0RE1RC_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1680_19 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_0LE1LD_1LA0RE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_20 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RC_0LD0LE_1RA1RC_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LC_0RD0RE_1LA1LC_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_21 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0LD1LE_1RF0LE_0RG1RA_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_0RD1RE_1LF0RE_0LG1LA_1LG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1680_22 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LE0LD_1RE0RF_1LD1RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RE0RD_1LE0LF_1RD1LG_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1680_23 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1RE0LD_0RF0LD_1LG1RA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1LE0RD_0LF0RD_1RG1LA_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1680_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RB0LE_0LD1LC_0LA1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1LB0RE_0RD1RC_0RA1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
