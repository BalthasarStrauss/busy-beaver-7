(* SBC7_10034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10034_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD0LD_1RE0LA_0RB1LG_0RD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10034_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RF0LD_0LE1LC_1LA0RC_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_0LF0RD_0RE1RC_1RA0LC_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_10034_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LB_---0RE_1LC0RG_1LB0RB_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_10034_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LB_---0RE_1LC0RG_1LE0RB_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10034_04 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0LE0RD_1LD0RA_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0RE0LD_1RD0LA_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10034_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0LE0RD_1LD0RA_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0RE0LD_1RD0LA_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10034_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_0LB1RD_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_0RB1LD_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10034_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1RE0RG_0RA0RD_0RC1LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10034_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1RE1RG_0RA0RD_0RC1LF_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10034_09 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0RD_1RE0LC_1RC1RG_---0LA_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10034_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RB1LC_1RE0RB_1LF1RG_0RD0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10034_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG0RE_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10034_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_---0LD_1LA0LG_1LB0RA_0LE0LG_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_---0RD_1RA0RG_1RB0LA_0RE0RG_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10034_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LA0RG_0RA1RB_0LD0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_1RA0LG_0LA1LB_0RD0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10034_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1RB1RF_0RG1RB_1LC0LA_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
