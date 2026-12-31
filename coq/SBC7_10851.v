(* SBC7_10851.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10851) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10851_00 : ~halts (TM_from_str "1RB1RC_0LC0LC_1RG1LD_0LE---_1LF0RF_0RA0LF_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10851_01 : ~halts (TM_from_str "1RB1RC_0LC0LD_1LF0RD_1LE1LB_0RA0LG_1RA1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RD_1RF0LD_1RE1RB_0LA0RG_1LA1RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10851_02 : ~halts (TM_from_str "1RB1RC_0LC0LD_1LF1RD_0RE1RG_0LC0RG_1RE0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10851_03 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_10851_04 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RD0LD_0RE0LF_1LB1RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10851_05 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RD1LB_0RA0LE_0RF0RG_1LB0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10851_06 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF---_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10851_07 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF---_0RA1LG_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10851_08 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF---_0RA1RG_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10851_09 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF---_1LG0RE_0RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10851_10 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF0RA_1LG0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10851_11 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF0RE_0RA1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10851_12 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LF_0RF0RE_0RA1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10851_13 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LG_0LF---_0RG1RF_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10851_14 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RE1LD_0LB0LG_0RF---_0RA0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
