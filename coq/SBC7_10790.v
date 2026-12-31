(* SBC7_10790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_00 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LG_1RE0LC_0LB0RA_0RE1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_01 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LG_1RE0LC_0LC0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_02 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LG_1RE0LC_0LC0RA_0RE1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_03 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LG_1RE0LC_1LC0RA_0RE1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_04 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LG_1RE0LC_1RA0RA_0RE1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10790_05 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RB1LE_0LC0RB_0RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10790_06 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_0LB0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_07 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_0LC0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_08 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_0LC0RA_0RE1LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10790_09 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_0LG0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_10 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_1LB0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_11 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_1LC0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_12 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_1LG0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10790_13 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RG_1RE0LC_1RA0RA_0RE1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_10790_14 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD1LC_0LF0LE_1LA---_1LE0RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD1RC_0RF0RE_1RA---_1RE0LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.
