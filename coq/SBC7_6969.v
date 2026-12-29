(* SBC7_6969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_00 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RF0RB_1LC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_01 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RF0RB_1LC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_02 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RF0RB_1LC1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6969_03 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RG0RF_0LD---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6969_04 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RG0RF_0RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6969_05 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_1RF0RB_0RG1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_06 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_1RF0RB_1LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_07 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_1RF0RB_1RG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_08 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_1RF0RB_1RG1LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_09 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RE_0LE0LA_0RF1RG_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_10 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RE_1RC0LA_0RF1RG_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_11 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6969_12 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0RE0LA_0RG0RF_0RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_13 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0RF_0LA0LE_1LC0LD_0LA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1RD_1RD0LF_0RA0RE_1RC0RD_0RA0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6969_14 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD1RF_1LA---_1RC0LA_0RG0RD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
