(* BEC7_287.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 287) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_287_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1RC0LE_1LA1RF_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_287_01 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LC_1LG1LE_1RF0LE_0RF0RD_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=10 *)
Lemma bec7_287_02 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0LF_0RB1RD_0LD0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RF1LD_0LE0RF_0LB1LD_0RD0RG_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;1] [0;0] [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_287_03 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1RE1RD_1LF0RF_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1LE1LD_1RF0LF_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_287_04 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RB_1RE0LB_1LF1RE_0LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LB_1LE0RB_1RF1LE_0RG0RF_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_287_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1LE1RD_0LF0LE_0RA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_287_06 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0LE_0LE0LG_1RF1LE_1RC0RF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_287_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RB_0LD0LE_1RA1RC_1LG0RE_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LB_0RD0RE_1LA1LC_1RG0LE_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_287_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RD_1LE1RG_1RF0LE_0RC0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LD_1RE1LG_1LF0RE_0LC0LA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_287_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1RF0LE_0LB1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1LF0RE_0RB1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_287_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RF_0LE0LD_1RA1LC_0RG1LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LF_0RE0RD_1LA1RC_0LG1RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_287_11 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_0LE0LD_0RA0LC_0RG0LC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_0RE0RD_0LA0RC_0LG0RC_0LD0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_287_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RE_0RE0LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_287_13 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1RD_0RG1LE_1LF1RE_0RC0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1LD_0LG1RE_1RF1LE_0LC0RF_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_287_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0RE1LD_1RF1LA_0RG1RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0LE1RD_1LF1RA_0LG1LE_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_287_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1LD_1RE1LD_0RF0RE_1LF1LA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_287_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LE1LG_1RB0RD_0RB1RE_0LC0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=3 qL=- d1=100 *)
Lemma bec7_287_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LE0RD_1RB0RB_1LF0RB_0LG0LC_1RD0LA") c0.
Proof. solve_becpos7_vm 1000%N 3%nat F B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_287_18 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RE0LD_0LC1RF_0RB1RA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LE0RD_0RC1LF_0LB1LA_1LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_287_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE0LE_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE0RE_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_287_20 : ~halts (TM_from_str "1RB---_1LC1LD_0RE0LD_0LC1RF_1LB0RD_1RE0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LE0RD_0RC1LF_1RB0LD_1LE0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_287_21 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1RD_0RD0RB_0RF1LE_1LF1LA_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_287_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1LE0RG_1RE1RF_1RD1LF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1RE0LG_1LE1LF_1LD1RF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_287_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RC0RF_0RG1RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LC0LF_0LG1LF_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_287_24 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RG_1LB0LF_1RD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LG_1RB0RF_1LD1LG_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
