(* SBC7_2703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2703_00 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RG1RF_0RB1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2703_01 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_1LB1RF_0RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2703_02 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_1LB1RF_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2703_03 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RF0LD_1LE0RC_1RB0LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2703_04 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RF0LD_1LE0RC_1RD0LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2703_05 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RF1LD_0LE---_1RF1LG_0RG0LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1LF1RD_0RE---_1LF1RG_0LG0RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_2703_06 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RG0LD_1LE---_1LF0LC_1LA0RA_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1LG0RD_1RE---_1RF0RC_1RA0LA_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_2703_07 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RG0LD_1LE---_1LF0LC_1LA0RC_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1LG0RD_1RE---_1RF0RC_1RA0LC_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2703_08 : ~halts (TM_from_str "1RB0LD_1LB1LC_0RA---_0LE1RF_1RF1LG_0RG0LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_0LA---_0RE1LF_1LF1RG_0LG0RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2703_09 : ~halts (TM_from_str "1RB0LD_1LB1LC_0RA1RF_1RE0LG_0RC0RE_1LD1LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2703_10 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD0RD_0LE0RD_1RF1LG_0RC---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD0LD_0RE0LD_1LF1RG_0LC---_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2703_11 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD0RD_0LE1LF_1RF1LE_0RC1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD0LD_0RE1RF_1LF1RE_0LC1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2703_12 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD0RD_0LE1LF_1RF1LG_0RC---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD0LD_0RE1RF_1LF1RG_0LC---_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2703_13 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD0RD_0LE1LF_1RF1LG_0RC---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD0LD_0RE1RF_1LF1RG_0LC---_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2703_14 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD0RD_0LE1LF_1RF1LG_0RC0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD0LD_0RE1RF_1LF1RG_0LC0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
