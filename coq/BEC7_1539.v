(* BEC7_1539.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1539) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1539_00 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1539_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_0LA1LC_0LF1LG_0RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_02 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LB0LF_1RC1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LF0LG_1RB0LD_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LA0LF_---1LE_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1LB0LF_0RB1LE_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LD0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1RB0LF_1LG1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1539_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_1LB1LA_0LD0LB_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1539_09 : ~halts (TM_from_str "1RB1LE_0LC1LB_1RE0LD_1RA1LA_1RF0LG_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1539_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_1LC0LE_1LA1LF_0LG0RF_1LB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1539_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LA_0LA0RD_1LF0LE_1LD0LG_---1RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1539_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RC_0LE0LD_1RA0RC_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LC_0RE0RD_1LA0LC_1RG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1539_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RC_1LA0RB_1RD0LE_1LC1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LC_1RA0LB_1LD0RE_1RC1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1539_14 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_0RE0LC_0RF1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_0LE0RC_0LF1LF_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1539_15 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_0LA1LD_1LF1LF_1RD0LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1539_16 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RB1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1539_17 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD1RF_---0LE_1LA0LE_1RG0RF_0LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1539_18 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LA1LC_1RE1RD_1RB0RE_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1539_19 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1LB_0LE1LB_1RA---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1539_20 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0LE0RD_0RA1LE_1LG0LA_0LA---") c0.
Proof. solve_bec7_vm 1000%N 4%nat C D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1539_21 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD0LB_1LA1LG_0RB0RE_0LC0RA_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1539_22 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LC1RF_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RC1LF_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1539_23 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_1LE0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_1RE0LB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=01 *)
Lemma bec7_1539_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_1LB0LD_1RD1RE_1RA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_1RB0RD_1LD1LE_1LA0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
