(* SBC7_3813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3813_00 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RG_1LC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LG_1RC0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3813_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RG_1LC0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LG_1RC0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3813_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB0RG_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB0LG_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3813_03 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB1RG_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB1LG_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3813_04 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB1RG_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB1LG_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3813_05 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB1RG_1LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB1LG_1RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3813_06 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LB0LB_1RB1RG_1LC0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA0LD_1RB0RB_1LB1LG_1RC0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3813_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1LC---_1RG1RC_0RB1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3813_08 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1RE0RG_1RC0RE_1LB0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3813_09 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1RE1RG_1RC0RE_1LB0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_3813_10 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA0RD_1RE1RG_1RC0RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3813_11 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC---_1RF0LC_0LG0RE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC---_1LF0RC_0RG0LE_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3813_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1RD_0LE0LF_1RC0RF_0RB1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3813_13 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1RD_0LE0RB_1RC0RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3813_14 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1RD_0LE0RE_1RC0RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
