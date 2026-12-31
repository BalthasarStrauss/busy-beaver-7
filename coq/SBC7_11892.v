(* SBC7_11892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11892_00 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1LE0LC_1RA1RE_0RE1LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_11892_01 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1LE0LC_1RA1RE_0RE1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11892_02 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1LE0LC_1RA1RE_0RE1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_11892_03 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1LE0RF_1RA1RE_0RE1LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11892_04 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1RE0LC_1RA1LE_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11892_05 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1RD_1RE---_1LF1LG_1RG0LE_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11892_06 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1RD_1RE1RD_1LF1LE_1RG0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11892_07 : ~halts (TM_from_str "1RB1RF_0LC0RC_1LE0RD_1LA1RB_1LA0RF_---0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1RE0LD_1RA1LB_1RA0LF_---0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11892_08 : ~halts (TM_from_str "1RB1RF_0LC0RC_1LE1RD_0RC1LB_1LA0RF_---0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1RE1LD_0LC1RB_1RA0LF_---0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11892_09 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE0RD_1RC1RG_1LA0LF_1LE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11892_10 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE0RD_1RC1RG_1LA0LF_1RF1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_11892_11 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_0LB0RE_1LA0LB_1RC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11892_12 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_0LC1LD_1RA0LF_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11892_13 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_0LC1LD_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11892_14 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB0LE_0RA1LG_0RA0LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB0RE_0LA1RG_0LA0RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
