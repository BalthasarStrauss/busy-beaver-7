(* SBC7_2279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2279_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_0LF0RB_1LD1LF_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_0RF0LB_1RD1RF_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2279_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_0LF0RB_1LD1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_0RF0LB_1RD1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_0RB0LC_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_0LB0RC_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2279_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_0RB0LC_1LG1LF_0LA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_0LB0RC_1RG1RF_0RA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_0RB0RB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_0LB0LB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2279_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_0RB0RB_1LG1LF_0LA1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_0LB0LB_1RG1RF_0RA1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_1LC0RB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_1RC0LB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_1LD0RB_0RA1LF_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_1RD0LB_0LA1RF_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_1RG0LA_0RF1LB_1LD0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_1LG0RA_0LF1RB_1RD0LC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LE1RD_1RG0LA_0RF1LB_1LD0RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RE1LD_1LG0RA_0LF1RB_1RD0LF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2279_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RA0LD_0LE1RC_1RF0LA_0RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2279_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RA0LD_0LE1RC_1RF0LA_0RG---_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2279_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RA0LD_0LE1RC_1RF0LA_0RG---_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=010011 d1a=01 *)
Lemma sbc7_2279_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD0LB_0RF0LE_1LA0RD_1RG---_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2279_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
