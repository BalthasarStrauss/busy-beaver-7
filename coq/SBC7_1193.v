(* SBC7_1193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1193_00 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD1LB_0RE0LA_1RF1RF_0RG---_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1193_01 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1193_02 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1193_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_0LE0LA_1LF0RG_1LA1RE_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_---1RD_0RE0RA_1RF0LG_1RA1LE_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1193_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_0LE0LA_1LF0RG_1LA1RE_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_---1RD_0RE0RA_1RF0LG_1RA1LE_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1193_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LE1RD_1LA---_1RF1RD_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1193_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LE1RD_1LA---_1RF1RD_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_1193_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LE1RD_1LA---_1RF1RD_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1193_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD0RA_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1193_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD0RA_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1193_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD0RA_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1193_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD0RB_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1193_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD1LA_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1193_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD1LA_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1193_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RD0LD_1LA1LF_1LC0RG_1LB---_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LD0RD_1RA1RF_1RC0LG_1RB---_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
