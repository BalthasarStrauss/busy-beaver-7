(* SBC7_4431.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4431) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4431_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LG1LD_1RE0LB_1RB0RF_0RB0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4431_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LG1LD_1RE0LB_1RB0RF_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4431_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LG1LD_1RE0LB_1RB0RF_0RB1LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4431_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LC_1RE---_1RF0RF_0RB1RC_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4431_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LC_1RE0RC_1LF---_1LA1LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA0RC_1LE0LC_1RF---_1RA1RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4431_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LC_1RE0RC_1LF---_1LA1LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA0RC_1LE0LC_1RF---_1RA1RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4431_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RE0LF_0LE1RA_1LD1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4431_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RE0LF_0LE1RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4431_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RE0LF_1RB1RA_1LD1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4431_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0LD_1RE0LF_1RB1RG_1LD1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4431_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA0RB_1RE---_1RF0RF_0RB1RC_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4431_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1RC1RE_---0RF_0RB1RG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4431_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1RE---_1LF0RF_0RB0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4431_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_1RE---_1RG0RF_0RB1LF_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4431_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE---_1LF0RF_0RB0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
