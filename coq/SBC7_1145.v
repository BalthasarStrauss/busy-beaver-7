(* SBC7_1145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1145_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1RE1RE_0RB0LD_---1RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1145_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1RE1RE_0RB0RB_---1RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010 d1=110 d1a=1 *)
Lemma sbc7_1145_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1RE1RE_1LD0RB_---1RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1145_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_1RE1RE_1RB0RF_---0RB_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1145_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1RD_1RF0LE_---1LA_1LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1145_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LB1LD_1LA0RA_---1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1145_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LB1LD_1LA1LD_---1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1145_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LB1RD_1LA1LD_---1RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1145_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0LF_0RA1RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0RF_0LA1LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1145_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0LF_0RA1RA_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0RF_0LA1LA_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1145_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0LF_0RA1RA_1RB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0RF_0LA1LA_1LB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1145_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0LF_0RA1RA_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0RF_0LA1LA_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1145_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0LG_0RA1RF_1RB---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0RG_0LA1LF_1LB---_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1145_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1LB0LG_0RA1RF_1RB---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_1RB0RG_0LA1LF_1LB---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1145_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_1RE0LA_0RF1RD_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
