(* SBC7_5622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5622_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF0RG_1RA0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5622_01 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF1RG_1RA0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5622_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF1RG_1RA0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5622_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF1RG_1RA0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5622_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF1RG_1RA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LC_0RB1LF_1RA1RD_0LG---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5622_06 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0LD_0LC1LG_0RF1LG_1RB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA0RD_0RC1RG_0LF1RG_1LB0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5622_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0LD_1LA1LF_1LC1RG_0LE---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_1RA0RD_1RA1RF_1RC1LG_0RE---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_0LG1RF_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5622_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
