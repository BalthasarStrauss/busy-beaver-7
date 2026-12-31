(* SBC7_10919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10919_00 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RE1RD_1RE1LF_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10919_01 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE0LF_1LB---_0RA1LB_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10919_02 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10919_03 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE1RB_1LB---_0RA1LB_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10919_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0RD_0LE0RF_1LB---_0RA1LC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10919_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0RD_0LE0RF_1LB---_0RA1LC_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10919_06 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF1LD_1LE1RE_0LC0LB_0RA---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_1LF1RD_1RE1LE_0RC0RB_0LA---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10919_07 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10919_08 : ~halts (TM_from_str "1RB1RC_0LC1LA_0LG1RD_0RE0RF_0LF0RC_1LC---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10919_09 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_10919_10 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RD0LD_0RE0LF_1LB1RF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10919_11 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RE1LD_0LB0LG_0RF---_0RA0RE_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10919_12 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RE1LD_0LB0LG_0RF0LC_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10919_13 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RE1LD_0LB0LG_0RF0LE_0RA0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10919_14 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RE1LD_0LB0LG_0RF0LE_0RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
