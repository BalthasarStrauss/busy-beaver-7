(* SBC7_865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LF0RB_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RF0LB_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LF0RE_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RF0LE_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LF1LC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RF1RC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1LF1LE_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1RF1RE_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_865_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1RC0RB_0LF0RG_1RD0LG_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_865_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1RC0RB_0LF1RB_1RD0LG_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1RF0RB_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1LF0LB_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_865_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1RF0RE_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1LF0LE_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_1RF1LE_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE0LD_1LF1RE_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_865_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LB0LC_0RA0RE_0RD1LG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB0RC_0LA0LE_0LD1RG_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_865_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0RE0RG_1RA0LB_1RD0LD_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0LD0LC_1LF1LB_0RB1LG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_0RD0RC_1RF1RB_0LB1RG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_865_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0LE0LD_1LF1LB_0RB1LG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_0RE0RD_1RF1RB_0LB1RG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LE_1RD1LC_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_865_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB1RC_1RD0LD_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
