(* SBC7_10579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1LA0LF_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1RA0RF_1LC0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1LA0RF_0LF0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1RA0LF_0RF0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1LA1LF_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1RA1RF_1LC0LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_10579_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1RA0LF_0RG0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1LA0RF_0LG0LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_04 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1RA0LF_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1LA0RF_1LC0LG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_05 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1RA0RF_0LF0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1LA0LF_0RF0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_06 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1RA1LF_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1LA1RF_1LC0LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_07 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_0LE0LB_1LC---_1LA1LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_0RE0RB_1RC---_1RA1RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10579_08 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_1LE0LB_1LC---_1LA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_1RE0RB_1RC---_1RA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10579_09 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD0RG_1LE0RB_0RB0LF_0LA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10579_10 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD1RG_1LE0RB_0RB0LF_0LA0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10579_11 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LC1RD_1RE---_1LF0RB_0RB0LG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10579_12 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LC1RD_1RE---_1LF0RB_0RB0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10579_13 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LC1RD_1RE---_1LF0RB_1RF0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10579_14 : ~halts (TM_from_str "1RB1RA_1RC0LE_0LD1RF_---0LE_0LA1LE_0LA0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
