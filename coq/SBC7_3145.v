(* SBC7_3145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3145_00 : ~halts (TM_from_str "1RB0LE_0LC1LA_0RG0LD_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_0LG0RD_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3145_01 : ~halts (TM_from_str "1RB0LE_0LC1LA_0RG0LD_1LA---_0LF1RD_1LC0RC_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_0LG0RD_1RA---_0RF1LD_1RC0LC_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3145_02 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LA0RD_1RC1LB_1LF---_1RC0LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_1RA0LD_1LC1RB_1RF---_1LC0RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_3145_03 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LD1LC_1LA1LB_1LF1RG_0RG---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_1RD1RC_1RA1RB_1RF1LG_0LG---_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_3145_04 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LD1LC_1RD1LB_1LF1RG_0RG---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_1RD1RC_1LD1RB_1RF1LG_0LG---_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3145_05 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LG0RD_1RE0LB_0RF0LG_1RC---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_1RG0LD_1LE0RB_0LF0RG_1LC---_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3145_06 : ~halts (TM_from_str "1RB0LE_0LC1LA_1LG0RD_1RE0LB_0RF0LG_1RC---_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RA_1RG0LD_1LE0RB_0LF0RG_1LC---_1LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3145_07 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RG0RD_1RE---_1LF1RG_1RC1LA_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3145_08 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RD1RC_1RE0RA_0LF1RG_1LB0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3145_09 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE0RD_1LA0RF_0RF1RG_1LG1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3145_10 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF1LD_0RA0RG_1LA---_1RG0RD_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3145_11 : ~halts (TM_from_str "1RB0LE_0LC1LC_0RG0RD_1LE1RC_0LF---_1RA0LA_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3145_12 : ~halts (TM_from_str "1RB0LE_0LC1LC_0RG1LD_0RA---_0LF1RC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0LG1RD_0LA---_0RF1LC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3145_13 : ~halts (TM_from_str "1RB0LE_0LC1LC_0RG1RD_0LA---_0LF0RF_1RC1LB_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0LG1LD_0RA---_0RF0LF_1LC1RB_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3145_14 : ~halts (TM_from_str "1RB0LE_0LC1LC_0RG1RD_0LA---_0LF1RC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RC_0LG1LD_0RA---_0RF1LC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
