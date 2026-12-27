(* BEC7_889.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 889) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_889_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD---_0LB0RD_1LG0LF_0RB1LE_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_889_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1RC0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_889_02 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1RA_1RE0LD_0LB0RF_0RB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1LA_1LE0RD_0RB0LF_0LB0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_889_03 : ~halts (TM_from_str "1RB0LE_1RC1LG_0RD0RC_0LE0RD_1LA1LF_1LA---_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_889_04 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RC_0LA1LD_0LB0LF_1RF0LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_889_05 : ~halts (TM_from_str "1RB0LF_0LC0LD_1LD0RC_0LE1LD_1RF1LA_1RC1LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_889_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF1LD_0LE1LE_1LC---_1LA0RB_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_889_07 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE1RD_1RE1RG_1LA0RC_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_889_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_1RE1RD_1RE1RG_1LA0RC_0LA1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LF_1LE1LD_1LE1LG_1RA0LC_0RA1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_889_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_889_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RA_1LE1RD_0LF0LE_1LB1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0LA_1RE1LD_0RF0RE_1RB1RD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_889_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0LE1RG_1RC1RE_0LA1LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0RE1LG_1LC1LE_0RA1RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_889_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LG_0RE0LC_1LA1RC_1LA0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0RG_0LE0RC_1RA1LC_1RA0RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_889_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LF1RD_0RE---_1RC0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1LC_1RF1LD_0LE---_1LC0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_889_14 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RF1LD_0LE---_0LB0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_889_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1RA_1LF---_1LA0LG_0RE0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_889_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LD_0RB1LA_1LF0LG_1LA0RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_889_17 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE1LD_0LE---_0LF0LG_1LA1RG_0RB1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_889_18 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_0LA1LE_1RG0LA_0LB1RC_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_889_19 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LE_0LF1LC_0LD---_1LA1RC_0RB1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_889_20 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE0RB_1LA0LA_0LE1LD_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD---_1RE0LB_1RA0RA_0RE1RD_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_889_21 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_889_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RF1RE_1LA0LG_0LA1LE_---0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_889_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RG1RE_1LA0LG_---1LE_0LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_889_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RG1RE_1LA0LG_---1LE_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
