(* SBC7_18017.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18017) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18017_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LE_1RF0LB_0RG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18017_01 : ~halts (TM_from_str "1RB0LD_0RC1LB_0LD1LE_1LA---_1RF1LG_0RA0RE_1RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18017_02 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0LE_1LA---_1RE0RF_0RA0RG_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18017_03 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1LE_1LA---_1RF1LG_0RA0RE_1RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18017_04 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_1RC0LE_1RA1LC_0RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18017_05 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LC1RD_1RA1LE_0LA1RA_0RG0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18017_06 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RD_1RE0LB_0RF1LF_0LA0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18017_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RD_0RE0LD_1LF1RA_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18017_08 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1LE_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18017_09 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LC1RD_1LA1RC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18017_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA0RG_1RF1RG_0RA0RE_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18017_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RD_1RF0LG_0RA0RE_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18017_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RD_1RF0RG_0RA0RE_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18017_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18017_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RF_1LA1RD_1RF0RG_0RA0RE_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
