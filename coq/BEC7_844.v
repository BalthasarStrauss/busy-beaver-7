(* BEC7_844.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 844) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_844_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RA_1LE0RG_1RB0LF_0LE1LD_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LA_1RE0LG_1LB0RF_0RE1RD_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_844_01 : ~halts (TM_from_str "1RB---_0LC0RE_0LC1LD_1LA0RF_0RG1RF_0RD0LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RC1RD_1RA0LF_0LG1LF_0LD0RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_844_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0RB0RD_0LF1LG_1RD1LB_1LA1RF") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C F (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_03 : ~halts (TM_from_str "1RB---_0LC1RC_1LF1LD_1LE1RD_1LA0LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_844_04 : ~halts (TM_from_str "1RB---_0LC1RE_1LA1LD_1LB0LF_1RB0RE_1LG0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_844_05 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_1RB0LF_1LD0RE_1LG0LG_1RD0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_844_06 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_0LE0LE_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_844_07 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0LF_0RB1RB_0LD0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF1LD_0LE0RF_0LB1LB_0RD0RG_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RC_0LE0RD_1LE1LA_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_844_09 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RF_1LE1LG_1LB1LD_0RC0RF_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RC_0LE0LD_0RG0LF_1LE1RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LC_0RE0RD_0LG0RF_1RE1LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_844_11 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1LG_0RE1RD_1LF0LG_1LG0LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1LD1RG_0LE1LD_1RF0RG_1RG0RC_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_844_12 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RC_1LE0RG_1LF1RE_1LB0LF_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LC_1RE0LG_1RF1LE_1RB0RF_0RC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_844_13 : ~halts (TM_from_str "1RB---_0RC0RE_0LC1LD_1LA0RF_0RG1RF_0RD0LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0RC1RD_1RA0LF_0LG1LF_0LD0RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_14 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_844_15 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1LE1RC_0RF0LE_0LD1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LB_1RE1LC_0LF0RE_0RD1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_16 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_1LF0RE_0LB0LG_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_844_17 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0RG_0LE0LC_1RC1RA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LF1LD_1RE0LG_0RE0RC_1LC1LA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_18 : ~halts (TM_from_str "1RB---_1LC0LA_1LC0LD_1RE1LD_1RF0RE_1LG0RF_0LC1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_844_19 : ~halts (TM_from_str "1RB---_1LC0LA_1RE0LD_1LC0LB_1RF1LE_1RG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_844_20 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF1LE_1LB1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF1RE_1RB1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_21 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LC_1RE1RF_0RF1RA_1RF0RG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RC_1LE1LF_0LF1LA_1LF0LG_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_22 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0LA0LE_1RF1LE_0RD0RF_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_844_23 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF0RC_0RG1RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF0LC_0LG1LA_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_844_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_0LF1RF_0RB1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_0RF1LF_0LB1LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.
