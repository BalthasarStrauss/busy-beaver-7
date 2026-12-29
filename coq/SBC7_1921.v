(* SBC7_1921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1921_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RG_1LE1LG_0LG1RB_1LC---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD0LG_1RE1RG_0RG1LB_1RC---_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1921_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD0RG_1RE0RB_0LE1LF_1RC1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1921_02 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD1RG_0RE1LF_1LA0RC_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD1LG_0LE1RF_1RA0LC_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1921_03 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD1RG_0RE1LF_1LA0RE_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD1LG_0LE1RF_1RA0LE_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1921_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD1RG_1LE---_1LA0LD_1LD0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD1LG_1RE---_1RA0RD_1RD0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1921_05 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD1RG_1RE1LF_0RF1LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_0RD1LG_1LE1RF_0LF1RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1921_06 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0LC_1LE1RA_1LF0LA_1RG0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0LF_1RE---_1LC1RA_0LG0LC_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_08 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0LF_1RE---_1LC1RA_0LG1RG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1921_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0LG_1RE1RA_1LA0LE_0LD---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_10 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0RG_1LE0LC_1LF---_0LA0RF_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_11 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0RG_1LE1LE_1LF---_0LA0RF_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0RG_1LE1RA_1LF---_0LA0RF_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_13 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0RG_1LE1RA_1LF---_0LA0RF_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_1921_14 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0RG_1LE1RA_1LF---_0LA0RF_0LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
