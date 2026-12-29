(* SBC7_6389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6389_00 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LG0LD_0LE1LF_1LA1LG_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RG0RD_0RE1RF_1RA1RG_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6389_01 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_0LE0LD_1RF1LD_0RG---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6389_02 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_0LE0LD_1RF1LD_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6389_03 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_0LE0LD_1RF1LD_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6389_04 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_0LE0LD_1RF1LD_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6389_05 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_1LE1LC_1RB1RC_1RG---_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6389_06 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA0LD_1LE1LC_1RB1RC_1RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6389_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RA1RD_1RF1LE_0LD0LE_0RG---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6389_08 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD1LC_1RE1LE_0LG0RA_---1LD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD1RC_1LE1RE_0RG0LA_---1RD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6389_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE0LD_0LC---_1RB0LA_0LG0RD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RE0RD_0RC---_1LB0RA_0RG0LD_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6389_10 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE0LD_0LC---_1RB0LA_0LG1LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RE0RD_0RC---_1LB0RA_0RG1RE_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6389_11 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LF1LD_0RE0LG_---1LF_1RA0LC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RF1RD_0LE0RG_---1RF_1LA0RC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6389_12 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LF1LD_0RE0LG_---1LF_1RA0LC_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RF1RD_0LE0RG_---1RF_1LA0RC_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6389_13 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LF1LD_1RE0LG_---0RF_1RA0LC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RF1RD_1LE0RG_---0LF_1LA0RC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6389_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LF1LD_1RE0LG_---0RF_1RA0LC_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_1RF1RD_1LE0RG_---0LF_1LA0RC_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
