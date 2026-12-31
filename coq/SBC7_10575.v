(* SBC7_10575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10575_00 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1LA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1RA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10575_01 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA0LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA0RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10575_02 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA0LG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA0RG_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10575_03 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LG_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RG_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10575_04 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_0LF0LE_1LC0LD_0RB0RF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LG_0RF0RE_1RC0RD_0LB0LF_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10575_05 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_0LF0RE_0RC0LC_1RE1LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10575_06 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_0LF0RE_0RC0LC_1RE1RC_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10575_07 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_0LF0RE_0RC0LE_1RE0LE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10575_08 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_0LF0RE_0RC1LD_1RE0LE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10575_09 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0LF_0LE1RE_0RG1LC_0LA1LD_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_10575_10 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0RA_1LE0RG_1LA1LF_1RD1LD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10575_11 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0RG_1LE0LF_1RA0LF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10575_12 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0RG_1LE0LF_1RA1RF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10575_13 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD1RG_1RE0LF_1LF1LA_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10575_14 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD1RG_1RE0LF_1LF1RA_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.
