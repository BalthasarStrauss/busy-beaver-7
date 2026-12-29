(* SBC7_5939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LG_0RC0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LG_0RD0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LG_0RD0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LG_1LA0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LG_1LE0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LG_1LG0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RB0RD_0LF1LE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1LB0LD_0RF1RE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5939_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RB0RD_1LG1LF_0LE---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA0RC_1LB0LD_1RG1RF_0RE---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_5939_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_0LF1RA_0RG1LD_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_0RF1LA_0LG1RD_0RB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1 *)
Lemma sbc7_5939_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_1RB1RA_1LC1LF_0LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_1LB1LA_1RC1RF_0RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1 *)
Lemma sbc7_5939_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_1RB1RA_1LC1LF_0LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_1LB1LA_1RC1RF_0RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1 *)
Lemma sbc7_5939_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_1RE1RA_1LC1LF_0LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_1LE1LA_1RC1RF_0RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_5939_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RD_0RG0LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LD_0LG0RG_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_5939_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RD_0RG1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LD_0LG1LB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_5939_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RD_1RD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LD_1LD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.
