(* BEC7_1423.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1423) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1423_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_0RE0LD_1LC1RF_0RB1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_0LE0RD_1RC1LF_0LB1LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1423_01 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RC_1LE0RG_1LF0RF_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LD1LC_1RE0LG_1RF0LF_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1423_02 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0RC_1LE1RD_1LA0LF_0LG1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1423_03 : ~halts (TM_from_str "1RB---_1LC1LG_0RF1RD_1LE1RD_0LB0LE_0RA1RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LF1LD_1RE1LD_0RB0RE_0LA1LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1423_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RA_1RE0RF_1LG1RF_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LA_1LE0LF_1RG1LF_0RE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_0RF0RG_1RA1RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_0LF0LG_1LA1LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_06 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1LB0RF_1RD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1RB0LF_1LD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1LF_1RA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1RF_1LA0LG_1LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1423_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LA1LD_0LE0RF_1LC0LD_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1423_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LF_1LE1RD_0RF0LE_0LD1RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RF_1RE1LD_0LF0RE_0RD1LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_10 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_11 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1LE_0LF1LC_1RB1LE_1RG1LD_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1423_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0LA0LE_1LD0LF_1LG0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1423_13 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LE_0RB0RE_1LF1RA_0LG1LC_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD0RE_0LB0LE_1RF1LA_0RG1RC_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1423_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA0RG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA0LG_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1423_15 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE1LB_1RA1LF_1RC0LF_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE1RB_1LA1RF_1LC0RF_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_16 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0LD_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_17 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_18 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RE_1LA0LG_1LF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1423_19 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RF1LE_1LA1LF_1RG1RG_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1423_20 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LG0LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1423_21 : ~halts (TM_from_str "1RB---_1RC1LE_0LD1RG_0LA0RE_0LF0LE_1LB1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1423_22 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RC_1RE1RC_1LB0LF_1LE0LG_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1423_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RE1LC_0LF0RE_1RA1LB_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1423_24 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LD_1LE1LC_1RF1RC_1LA1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
