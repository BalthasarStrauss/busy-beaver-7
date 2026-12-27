(* BEC7_1019.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1019) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1019_00 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LD_0RE0RF_1LG1RF_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1019_01 : ~halts (TM_from_str "1RB---_1LC1LB_0LF0RD_1LE1RD_1LA0LB_1RG0LC_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1019_02 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1019_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF0LB_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF0RB_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1019_04 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LD_1LE1LD_0LF1LA_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1019_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1019_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1LD_1RF0LE_0LB0RF_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1019_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1RG0RG_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1019_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RA_0LE0LD_1RF0RC_1RG0LA_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LA_0RE0RD_1LF0LC_1LG0RA_0LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1019_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RC_0LD0LE_1RF1RC_0RG1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LC_0RD0RE_1LF1LC_0LG1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1019_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LG---_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1019_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RC_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1019_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0LA1LE_0LF0LF_0RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1019_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_0LD0LE_1RA1RC_1LE1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_0RD0RE_1LA1LC_1RE1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1019_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RF0LE_1LG0LD_1RA0RF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LF0RE_1RG0RD_1LA0LF_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1019_15 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RC_1LE0LD_1RB0RG_1RE0LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LC_1RE0RD_1LB0LG_1LE0RF_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1019_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1LE0LE_0RF0LD_1RD1RA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1RE0RE_0LF0RD_1LD1LA_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1019_17 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0LE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1019_18 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RF1LE_1LA1LF_1RG0RE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1019_19 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF1LG_1LA0LE_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1019_20 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF0RB_1LA0LG_1LF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1019_21 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LE0LD_0RE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1019_22 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RA_0LE0RC_0LF0LB_0LB1LG_1LF0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1019_23 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0LB0LF_0LB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1019_24 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RC_0LD0LE_0RG0LF_1RA1LE_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LC_0RD0RE_0LG0RF_1LA1RE_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
