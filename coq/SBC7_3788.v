(* SBC7_3788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3788_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LG1RD_0RE---_1RF1RC_0RB0LC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3788_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LG1RD_0RE---_1RF1RG_0RB0LC_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3788_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_0LG1RD_0RE---_1RF1RG_0RB0LC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RB1LA_1RE0RG_1RA0RC_1LA1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_04 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RB1LA_1RE1RG_1LF0RC_1LA1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_05 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RB1LA_1RE1RG_1RA0RC_1LA1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_06 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RB1LA_1RE1RG_1RA0RC_1LA1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RB1LA_1RE1RG_1RF0RC_1LA1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3788_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RE1LA_0RB0LA_1RF---_1LG1RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG0LD_0LE1RE_1LA1LB_0RC---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_0LG0RD_0RE1LE_1RA1RB_0LC---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3788_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LA_1RE0LA_1RA0RC_1LA1RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3788_11 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LA_1RE1RE_1RA0RC_1LA1RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3788_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1RD_1RE1LG_1LA0RF_1RB1LC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3788_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_1RE---_1RF0RF_0RB0LG_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3788_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LC_1RE0RD_1LC0RD_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RC_1LE0LD_1RC0LD_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
