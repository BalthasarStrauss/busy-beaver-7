(* SBC7_136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_0RG0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC0LF_1RG0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_02 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RE0LC_1RC1LF_0RG0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0RD_1RG0LC_0LF---_0RG0RB_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_136_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_1LE1LD_0LB1LG_1RB0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA0RD_1RE1RD_0RB1RG_1LB0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_05 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0RD_1RF0LE_1LA---_1RC1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_136_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0LD_1LB0LG_---0RF_0RA1RC_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0RD_1RB0RG_---0LF_0LA1LC_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_136_07 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0RD_0RB0LE_1LA1RG_1RC---_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_08 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RF0RD_0RG0LE_1LA0RD_1RE---_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_136_09 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG0RD_0RB0LE_1LA1LF_1RE1RC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_136_10 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RF0LD_0LE0LE_1LC0RE_1RA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=001001 d1a=- *)
Lemma sbc7_136_11 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RD0LB_---0LE_1RC1LA_1RG0RF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RF_1LD0RB_---0RE_1LC1RA_1LG0LF_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_136_12 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RE0LD_1RE0LA_1RB0LF_---0RG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_136_13 : ~halts (TM_from_str "1RB0LA_1LC1LG_---0LD_0LE1LB_1RF0LA_0RG1RE_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_136_14 : ~halts (TM_from_str "1RB0LA_1LC1LG_0RG0LD_0RE0LA_0LF0RB_1RA1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
