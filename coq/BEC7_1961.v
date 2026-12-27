(* BEC7_1961.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1961) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1961_00 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0RE_0RF1RE_0RC0LF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0LE_0LF1LE_0LC0RF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1961_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LE1LD_0LB0RF_1RC1RF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1961_02 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1LD_1LE0LF_1RC1RG_1LG0LA_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1961_03 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1LD_1RE1LF_0LF1LE_1RA0LE_0LF0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1961_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_0LE0LB_0LC0LD_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RC_0LE0LD_1RA0RC_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LC_0RE0RD_1LA0LC_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_06 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1RE_1LF1LA_1RF1LE_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1LE_1RF1RA_1LF1RE_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1RF0RC_0LF1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1LF0LC_0RF1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1961_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE1LG_1RC0LF_1LE1LF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1961_09 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RF_0LE0LD_1RA1LC_1RE1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LF_0RE0RD_1LA1RC_1LE1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1961_10 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_1LE0LD_0RB1LF_1LD1RF_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_1RE0RD_0LB1RF_1RD1LF_1LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LF0RB_1RE1LD_0RB0RE_1LA0LG_0RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1961_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1RB_0RF1RG_1LD1RF_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1LB_0LF1LG_1RD1LF_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1961_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_1RB1LA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_1LB1RA_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1961_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RD_0RB1RC_1RA1LF_0LE0LG_0LF1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1961_15 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RE1RD_1LC0RG_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF1LD_0LE1LD_1RC0LG_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_16 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LB_1RE1LD_0LF0RE_0RD0LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RF0RG_1LF1LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LF0LG_1RF1RD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RF0RG_1LF1RD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LF0LG_1RF1LD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1961_19 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RA0RF_1LG0RC_1RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LA0LF_1RG0LC_1LG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1961_20 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RB_0RF1RE_0RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LB_0LF1LE_0LG0RA_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1961_21 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RG1RF_1RF0RA_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LG1LF_1LF0LA_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1961_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1RA0LF_1RD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1LA0RF_1LD1LG_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1961_23 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RG_1RF1LE_1LD0RD_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LG_1LF1RE_1RD0LD_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1961_24 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RG_0RF0LE_1LA1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LG_0LF0RE_1RA1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
