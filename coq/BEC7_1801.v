(* BEC7_1801.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1801) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1801_00 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_1RE0LG_0RF1RB_1LG1RC_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_1LE0RG_0LF1LB_1RG1LC_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1801_01 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0LD_0LE0LD_0RF1LF_1RC0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG0RD_0RE0RD_0LF1RF_1LC0RC_0LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1801_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_1RE1LD_1RC0RE_0LG1LC_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1801_03 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0LE0LB_1LC0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1801_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_1RC0LE_1LC0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1801_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC1RD_1RB0LF_0LE1LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC1LD_1LB0RF_0RE1RC_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1801_06 : ~halts (TM_from_str "1RB---_1RC0LB_1RD1LF_1LE1RD_1LB0LE_1RG0RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1LD1RF_1RE1LD_1RB0RE_1LG0LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1801_07 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE1RB_1LF0LE_1LG0LB_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE1LB_1RF0RE_1RG0RB_0RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1801_08 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1RG0RG_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_1801_09 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1RG1LB_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1801_10 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RF0LE_0LD1RC_1RA0LC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LF0RE_0RD1LC_1LA0RC_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1801_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RF1LE_0LC1LA_1RB1LF_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1801_12 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RE_1LF0LE_0RG0LF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LE_1RF0RE_0LG0RF_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1801_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LG0RF_1LG1RD_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1801_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LA_0LF0RD_1RE1LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1801_15 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_1LF0LF_0LG0RE_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1801_16 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB0LE_0RA1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1801_17 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RF_1LE1RD_1LB0LE_0RA0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1LD1LF_1RE1LD_1RB0RE_0LA0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1801_18 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RG_1LE1RC_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LG_1RE1LC_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1801_19 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RC_1LE0RG_1LF0RF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1LC_1RE0LG_1RF0LF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1801_20 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LB_0LE0LD_1RE0RF_0LG1RF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RB_0RE0RD_1LE0LF_0RG1LF_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1801_21 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LC_0RD0RE_1LA1LF_1LC1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RC_0LD0LE_1RA1RF_1RC1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1801_22 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LD1LA_0LE---_1RG0RF_1RE1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1RD1RA_0RE---_1LG0LF_1LE1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_1801_23 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RG1LD_0LE0RG_1LF---_1LA0LG_1LC0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1801_24 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1RD_0RF0LE_0LB0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LG_1RE1LD_0LF0RE_0RB0LA_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
