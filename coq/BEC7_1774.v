(* BEC7_1774.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1774) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1774_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA0LF_1LG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA0RF_1RG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1774_01 : ~halts (TM_from_str "1RB---_1LC1RA_1LC1RD_1LE0RD_0LE1RF_0LG0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RC1LD_1RE0LD_0RE1LF_0RG0LC_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1774_02 : ~halts (TM_from_str "1RB---_1LC1RA_1LE0LD_0LB0LC_1RF1RF_1RD0RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RE0RD_0RB0RC_1LF1LF_1LD0LG_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1774_03 : ~halts (TM_from_str "1RB---_1LC1RA_1LG0LD_1RE0LC_0RF1RB_1LC1RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RG0RD_1LE0RC_0LF1LB_1RC1LG_0LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1774_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LE_1RF1LE_1LD0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RE_1LF1RE_1RD0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1774_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1LC_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1RC_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1774_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0RF_1RA1RD_0RG0LB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LG0RB_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1774_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LF_0RG1RF_0RD1RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RF_0LG1LF_0LD1LA_1RC1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1774_08 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_0LF0RF_1RD1RA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_0RF0LF_1LD1LA_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1774_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0LC0RF_1RG0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0RC0LF_1LG0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1774_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_0LF0RF_1RB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_0RF0LF_1LB0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1774_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LB0LD_1RE1LD_1RF0RE_1LG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1774_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RA1RD_1LE0RD_0LE0LC_1LF0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LA1LD_1RE0LD_0RE0RC_1RF0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1774_13 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_0LA1LC_1LB1LF_0RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1774_14 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF1LE_1LC1LE_1LB0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1774_15 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1RE0LC_1LB1LE_1LA1LD_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1774_16 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RF0LE_1LD0LD_1RG1RA_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_0LF0RE_1RD0RD_1LG1LA_0LG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1774_17 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RE_1LF0LE_0RG0LF_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LE_1RF0RE_0LG0RF_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1774_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_0RG1LF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_0LG1RF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1774_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_1LE1RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RE1LG_0RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1774_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1LC1RE_1LB1RA_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1RC1LE_1RB1LA_0LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1774_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_0RF0LE_1LD0LD_1RC1RA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LG_0LF0RE_1RD0RD_1LC1LA_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1774_22 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_0LE1LB_1RA1LF_1RC0LF_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_0RE1RB_1LA1RF_1LC0RF_0LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1774_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LG0LC_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1774_24 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LB_1RE1LF_0LE0LG_0LA0RD") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
