(* SBC7_1651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1651_00 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LD0LD_0LE0RG_1LF---_1RD1LB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_0RD0RD_0RE0LG_1RF---_1LD1RB_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1651_01 : ~halts (TM_from_str "1RB0LB_1LC1LD_0RB0LD_1LA1RE_---0RF_0LG1RF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_0LB0RD_1RA1LE_---0LF_0RG1LF_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1651_02 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_0RE1RF_0LC1RG_---0RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_0LE1LF_0RC1LG_---0LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1651_03 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_0RE1RG_0LF1RE_1LA0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_0LE1LG_0RF1LE_1RA0LA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1651_04 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_1LA1RE_---0RF_0LG1RF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_1RA1LE_---0LF_0RG1LF_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1651_05 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_1LE1RF_1RB1LB_---0RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_1RE1LF_1LB1RB_---0LG_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1651_06 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA0LD_1LE1RF_1RF1LB_---0RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RA0RD_1RE1LF_1LF1RB_---0LG_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1651_07 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LB1RA_0LE0LA_1LF0RE_0RG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RB1LA_0RE0RA_1RF0LE_0LG---_0LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1651_08 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LB1RA_1LE0LA_1LF0RG_0RE---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_1RB1LA_1RE0RA_1RF0LG_0LE---_0LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1651_09 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RA0RB_0LE---_1RF1LE_1RG0RC_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1651_10 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1LA_0RF0LB_1LD0RD_---1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1651_11 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1LA_0RF0LB_1RG0RD_---1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1651_12 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1LA_0RF1RC_1RG0RD_---1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1651_13 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1LA_1RF0LB_1RG0RD_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1651_14 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RF1LA_---0LE_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
