(* BEC7_718.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 718) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_718_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1LE0RB_0RF0RB_1RG1RE_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1RE0LB_0LF0LB_1LG1LE_0LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_718_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RB_0RG0RF_0LD1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LB_0LG0LF_0RD1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_718_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE1LD_1RF0RF_1LF0RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE1RD_1LF0LF_1RF0LG_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_718_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1RE1LB_1RB1RF_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1LE1RB_1LB1LF_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_718_04 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_718_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_1RB0LF_0LE1LC_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_1LB0RF_0RE1RC_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=11 d1=11 *)
Lemma bec7_718_06 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RG_1RC1LE_1LB1LF_1LA1LE_1LD0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat E G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_718_07 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC0RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC0LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_718_08 : ~halts (TM_from_str "1RB---_1RC0RB_0LC1LD_0LF0RE_1LF1LA_1LG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_718_09 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RF_0LE0LG_0RG1LF_1RC0LF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LF_0RE0RG_0LG1RF_1LC0RF_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_718_10 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RC_1LE0LE_1RF1LD_0LG0RB_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_718_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1RA0LF_0RB1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1LA0RF_0LB1LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_718_12 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1LE0RB_1LF1RE_1LC0LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_1RE0LB_1RF1LE_1RC0RF_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_718_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE0LG_1RA1LF_1RC0LF_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE0RG_1LA1RF_1LC0RF_0LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_718_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE0LB_1RD0LF_0RB0LE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE0RB_1LD0RF_0LB0RE_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_718_15 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RE1RG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_718_16 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LA_0LF0RD_1LG1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_718_17 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RF0LG_1LA1RD_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_718_18 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_0RG1RE_1LA0LF_1LE1LG_0LE1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_718_19 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_1RE0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_718_20 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE1RG_0LF1LE_1LA0LC_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_718_21 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LB0LG_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_718_22 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RC_0LD0LE_0RG0LF_1RG1LE_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LC_0RD0RE_0LG0RF_1LG1RE_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_718_23 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RF_0RA1LE_0LD0LE_0RG0LC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LF_0LA1RE_0RD0RE_0LG0RC_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_718_24 : ~halts (TM_from_str "1RB---_1RC1RD_0LD0RC_1RA1LE_0RF1LF_1LB0LG_0LE1RE") c0.
Proof. solve_bec7_vm 1000%N 4%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
