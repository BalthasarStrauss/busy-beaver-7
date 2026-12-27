(* BEC7_321.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 321) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_321_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1RG_1RE0RF_1LC1RF_0RD0LA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1LG_1LE0LF_1RC1LF_0LD0RA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_321_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_0RE1RF_1LC1RE_1RA0LB_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_0LE1LF_1RC1LE_1LA0RB_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_321_02 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0LD_0LE1LD_1RF1LD_0RG0RA_0RD0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_321_03 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1LD_0RB0LF_1LG1RD_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_321_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_1RE1LG_0LF0RE_1RD1LB_1LC1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_321_05 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LB1RE_0RF1RD_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RB1LE_0LF1LD_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_321_06 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LG_1LE0RD_0LB1LF_1LE1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RE0LF_0LA1LE_0LG1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_321_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RB_0LD0LE_1RA1RC_1LG0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LB_0RD0RE_1LA1LC_1RG0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_321_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LD1LE_1LF1LG_1LA1LE_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RD1RE_1RF1RG_1RA1RE_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_321_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RD_1LE---_0LF0LE_0RA1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LD_1RE---_0RF0RE_0LA1LG_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_11 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LC_1RE0RD_0LG0RF_1LB0RE_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_321_12 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RF_1RC1RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_321_13 : ~halts (TM_from_str "1RB---_1LC0LG_0RA1RD_1LE1RD_1LF0LE_0RF1RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LA1LD_1RE1LD_1RF0RE_0LF1LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_321_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RB0LD_0LE0LC_0RB0LA_0RG1RF_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LB0RD_0RE0RC_0LB0RA_0LG1LF_1RB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_321_15 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LD_0RB1RF_0RA1RE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RD_0LB1LF_0LA1LE_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_321_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_321_17 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_1LE1RF_1LG0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_1RE1LF_1RG0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_321_18 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LD_0LF1RG_0RB1RF_1RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RD_0RF1LG_0LB1LF_1LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_1RF0RF_0RG0LE_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_1LF0LF_0LG0RE_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1LD0RF_0RG1RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1RD0LF_0LG1LF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RF_1LE1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LF_1RE1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_321_22 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1LC0RF_1RD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1RC0LF_1LD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_23 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0LE0RC_1LC0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_321_24 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LD_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD1RD_1LA0LE_1RF1LE_0RD0RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
