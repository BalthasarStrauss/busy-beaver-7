(* SBC7_1579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1579_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1RD_1RE1LD_0RC0RC_0LG0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RF1LD_1LE1RD_0LC0LC_0RG0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1579_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1RD_1RE1LD_0RC0RC_0LG0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RF1LD_1LE1RD_0LC0LC_0RG0RA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1579_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1RD_1RE1LD_0RC0RC_1LG0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RF1LD_1LE1RD_0LC0LC_1RG0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_1579_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LF1RD_1RE1LD_0RC0RC_1LG0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RF1LD_1LE1RD_0LC0LC_1RG0RA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1579_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG0LD_1RE1LC_0RF0RF_1LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG0RD_1LE1RC_0LF0LF_1RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1579_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG0LD_1RE1LD_0RF0RF_1LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG0RD_1LE1RD_0LF0LF_1RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1579_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_0RE0RE_1LB1RF_1RD1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1RD_0LE0LE_1RB1LF_1LD1RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1579_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1LE---_1RF1LE_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_1579_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1RC0RE_0LD1RF_1RD1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1RD_1LC0LE_0RD1LF_1LD1RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=01 *)
Lemma sbc7_1579_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1RC0RE_1LB1RF_1RD1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1RD_1LC0LE_1RB1LF_1LD1RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1579_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1RE---_1RF1LE_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1579_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1RE1LC_0RF0RF_1LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1RD_1LE1RC_0LF0LF_1RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1579_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1LD_1RE1LD_0RF0RF_1LB1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1RD_1LE1RD_0LF0LF_1RB1LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_1579_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1RD_1RF1LE_---0LD_0RC0RC_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1LD_1LF1RE_---0RD_0LC0LC_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_1579_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG1RD_1RF1LE_---1LD_0RC0RC_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG1LD_1LF1RE_---1RD_0LC0LC_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
