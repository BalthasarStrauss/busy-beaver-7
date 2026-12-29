(* SBC7_4099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4099_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LB_0LF0LE_1RA0RE_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RB_0RF0RE_1LA0LE_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4099_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LB_1RG0LE_1RA0RE_0LB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RB_1LG0RE_1LA0LE_0RB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_4099_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LB1LA_0RB1RE_0RF1RB_0LG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4099_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LB1LA_0RB1RE_0RF1RB_0LG1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_4099_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LB1LA_0RB1RE_0RF1RB_1LG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_4099_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LB1LA_0RB1RE_0RF1RB_1LG1LC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4099_06 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RA1LD_1LE0RB_1LA1LG_---0RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1LA1RD_1RE0LB_1RA1RG_---0LA_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4099_07 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RD0LD_1LE1LA_1RC0RF_0LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1LD0RD_1RE1RA_1LC0LF_0RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_4099_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0RB1RE_0RF1RB_0LG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4099_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0RB1RE_0RF1RB_0LG1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4099_10 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0RB1RE_0RF1RB_1LG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_4099_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0RB1RE_0RF1RB_1LG1LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4099_12 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_0RB1RE_0RF1RB_1LG1LC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4099_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RF0LD_0RE0LA_0LC0RF_0RB1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4099_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_0LE1LB_1RF0LA_0RG1RB_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
