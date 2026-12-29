(* SBC7_2181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2181_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2181_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE1RD_1RD1LF_1LB0LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE1LD_1LD1RF_1RB0RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2181_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE1RD_1RD1LF_1LB0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE1LD_1LD1RF_1RB0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2181_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1RE1LF_1LD1RE_1LB0LD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1LE1RF_1RD1LE_1RB0RD_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2181_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LB_1LE1RF_1RD1LE_1RA0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2181_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LB_1RD1RE_0LF---_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RA1LC_1RB---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RA1LC_1RB---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RA1LC_1RB---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RA1LC_1RB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RF1LC_1RB---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RF1LC_1RB---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2181_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RF1LC_1RB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2181_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LD_0RE1LF_0LA1RC_0LC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_2181_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LF_1RE---_1RA1LE_0LG0LC_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.
