(* SBC7_7291.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7291) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7291_00 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD0RE_1LE0LD_1RF1LC_1RA0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7291_01 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LB1RD_0LE---_1RG0LF_1LE0LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7291_02 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LB1RD_0LE---_1RG0LF_1LE1LB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7291_03 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LB1RD_0LE---_1RG0LF_1LE1RD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7291_04 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD---_1LE0LD_0LF0LF_1RA1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD---_1RE0RD_0RF0RF_1LA1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7291_05 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD---_1LE0LD_1RB0LF_1LC1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD---_1RE0RD_1LB0RF_1RC1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7291_06 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD---_1LE0LD_1RB0LF_1LG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD---_1RE0RD_1LB0RF_1RG1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7291_07 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD0LE_1LA1LE_1LF---_1LC0RB_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010101 d1a=- *)
Lemma sbc7_7291_08 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD0RA_1LE---_0LF0LD_1RB0LC_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD0LA_1RE---_0RF0RD_1LB0RC_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_7291_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD0RD_1LE0LC_1LA0LF_0LC---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD0LD_1RE0RC_1RA0RF_0RC---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7291_10 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_0RE1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7291_11 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_0RF1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7291_12 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_1RB1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7291_13 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_1RB1LF_0LE1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7291_14 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_1RB1LF_0RC1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
