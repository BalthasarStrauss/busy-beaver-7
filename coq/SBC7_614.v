(* SBC7_614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_614_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE1RC_1LF0RF_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE1LC_1RF0LF_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_614_01 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE1RC_1RC0RF_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE1LC_1LC0LF_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_614_02 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LD_1LE0RF_1RD1LA_1RD0RF_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RD_1RE0LF_1LD1RA_1LD0LF_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_614_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_0RE1RC_0LA1LF_1LG1RF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_0LE1LC_0RA1RF_1RG1LF_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_614_04 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1LC1RE_1LF0RG_1RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1RC1LE_1RF0LG_1LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_614_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1LG1RC_0LA0RF_1LG1RF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1RG1LC_0RA0LF_1RG1LF_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_614_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1LG1RC_0LA1LF_1LG1RF_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1RG1LC_0RA1RF_1RG1LF_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_614_07 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1RE0RD_1LF0RD_1RE1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1LE0LD_1RF0LD_1LE1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_614_08 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1LD_0LC0RA_1LF0RF_1RG0LD_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RE1RD_0RC0LA_1RF0LF_1LG0RD_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_614_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RC0RD_1LE0RE_0LF0RB_0RB1LD_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LC0LD_1RE0LE_0RF0LB_0LB1RD_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_614_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_---0RE_1RF1RA_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_614_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF0LG_0RD0RF_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_614_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_614_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_614_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
