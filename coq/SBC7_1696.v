(* SBC7_1696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_1696_00 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF0LA_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_1696_01 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF0LD_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_1696_02 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF0RD_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1696_03 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF1RA_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_1696_04 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF1RB_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1696_05 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF1RC_1LD0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_1696_06 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RA_0LF1RE_0LB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_1696_07 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RB_1RE1RF_1LD0LA_1RB0LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1696_08 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD1LE_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1696_09 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_1696_10 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LD---_1LE0LD_1LF0RG_0RE1RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_0RD---_1RE0RD_1RF0LG_0LE1LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1696_11 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD---_1LA0LE_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1696_12 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD---_1LA1LE_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1696_13 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD1LE_0LE0LC_0RF1LD_0RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_0LD1RE_0RE0RC_0LF1RD_0LG---_1RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1696_14 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RD_0RG0LE_0LD1LF_0RC---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LD_0LG0RE_0RD1RF_0LC---_1RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
