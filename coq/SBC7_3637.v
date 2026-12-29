(* SBC7_3637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3637_00 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LA0LA_1LF1LB_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RA0RA_1RF1RB_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3637_01 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LG0LA_1LF0RA_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RG0RA_1RF0LA_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3637_02 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LG0LA_1LF0RG_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RG0RA_1RF0LG_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3637_03 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LG0LA_1LF1LF_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RG0RA_1RF1RF_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3637_04 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LG0LA_1LF1RD_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RG0RA_1RF1LD_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3637_05 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RF_0RB0LA_0LD1RC_1RG---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3637_06 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1RF_0RF0LA_0LD1RC_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3637_07 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0RG_0LE0RB_1LF1RE_0RE0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3637_08 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0RG_1LE0RB_1RD1LF_0RB1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3637_09 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1LF_0RE0RG_1LF1RA_0LC0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3637_10 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RG_0LE0RB_1LF1RE_0RE0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_3637_11 : ~halts (TM_from_str "1RB0LE_1RC0LE_0LD---_1LE1LA_1RF1LD_1RG0RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3637_12 : ~halts (TM_from_str "1RB0LE_1RC0LE_0LD---_1RF0LE_1LG0RD_1LA0RF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_0RD---_1LF0RE_1RG0LD_1RA0LF_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3637_13 : ~halts (TM_from_str "1RB0LE_1RC0LE_0LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3637_14 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD---_1LE1LA_0LF0RA_0LA0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD---_1RE1RA_0RF0LA_0RA0RG_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
