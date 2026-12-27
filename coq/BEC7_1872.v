(* BEC7_1872.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1872) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1872_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1LD_1RA0LF_1LB0LG_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1872_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1872_02 : ~halts (TM_from_str "1RB---_0LC1RA_1RF1RD_1LE0RD_0LE1LC_0RG0RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LF1LD_1RE0LD_0RE1RC_0LG0LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1872_03 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_0LE0RA_0RF1LG_1RC1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RE0LD_0RE0LA_0LF1RG_1LC1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1872_04 : ~halts (TM_from_str "1RB---_0LC1RF_0LE1LD_1LE0RG_1RB0LC_0LC1RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RE1RD_1RE0LG_1LB0RC_0RC1LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1872_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RB_0LE0RF_1LF0LD_0RG1LD_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LB_0RE0LF_1RF0RD_0LG1RD_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1872_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_1LE0LD_0RE0LF_1RA0RC_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_1RE0RD_0LE0RF_1LA0LC_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_1872_07 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RG_0RE1LD_1RF0LC_1RC0RE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LG_0LE1RD_1LF0RC_1LC0LE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1872_08 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LG_1LE1RG_1LF0LE_1LA1LG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RG_1RE1LG_1RF0RE_1RA1RG_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1872_09 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RD_1LE0RG_1RB0LE_1RB1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LD_1RE0LG_1LB0RE_1LB1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1872_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE0RF_0LF0LE_0RA1RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE0LF_0RF0RE_0LA1LG_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1872_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1RC_1LE0RD_0LF0LE_0RA1RA_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD1LC_1RE0LD_0RF0RE_0LA1LA_0RF0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1872_12 : ~halts (TM_from_str "1RB---_1LB0RC_1RD0RC_1LE0LF_1LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1872_13 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1872_14 : ~halts (TM_from_str "1RB---_1LB1RC_1RA0RD_1LE1RD_0RF0LC_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LA0LD_1RE1LD_0LF0RC_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1872_15 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0LD_1LC0LB_1RF1LE_1RG0RF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1872_16 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_0RF1RE_1LB1RE_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1872_17 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1872_18 : ~halts (TM_from_str "1RB---_1LC0RA_0RF1RD_0RB1RE_1LF1RE_1LG0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF1LD_0LB1LE_1RF1LE_1RG0RF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1872_19 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_1RF1RF_0RG1RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_1LF1LF_0LG1LA_1LG0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1872_20 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE1RB_0LF1RF_0RG1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE1LB_0RF1LF_0LG1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1872_21 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1RB_0RB1RD_0RF0LG_1LF0LA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1872_22 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_1RE0LD_0LB1RE_0RG1RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_1LE0RD_0RB1LE_0LG1LA_0RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1872_23 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_1RE1LD_1RA1RF_1RE1RB_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_1LE1RD_1LA1LF_1LE1LB_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1872_24 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_0LC1LE_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
