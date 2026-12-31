(* SBC7_12435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=1111 *)
Lemma sbc7_12435_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LD_0LE1RA_1LF0RC_1LB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RD_0RE1LA_1RF0LC_1RB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12435_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RE0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12435_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RE1LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12435_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LD_0RB1LE_0LC0RD_1LA0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12435_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE1RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RB1RA_0RE1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LE1LC_0RD1RA_0RE0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12435_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LE1LC_0RD1RA_0RE0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
