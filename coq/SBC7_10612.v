(* SBC7_10612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10612_00 : ~halts (TM_from_str "1RB1RB_0LC0LF_1LE0RD_1RC1RD_1RA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1RE0LD_1LC1LD_1LA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10612_01 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10612_02 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10612_03 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10612_04 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10612_05 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10612_06 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10612_07 : ~halts (TM_from_str "1RB1RB_0LC0LF_1RE1LD_1LB0RB_0RD1LA_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1LE1RD_1RB0LB_0LD1RA_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10612_08 : ~halts (TM_from_str "1RB1RB_0LC0LG_0RE0RD_1RE---_1RF0RB_1LA1RC_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10612_09 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RE1LD_1LB0LC_0RF0RF_1LF1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RG_1LE1RD_1RB0RC_0LF0LF_1RF1LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10612_10 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10612_11 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10612_12 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10612_13 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RF0LD_0RE1LC_1RA0RB_1RE1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10612_14 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RF1LD_1LE0RE_0LC1RF_0RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RG_1LF1RD_1RE0LE_0RC1LF_0LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
