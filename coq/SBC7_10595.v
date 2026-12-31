(* SBC7_10595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10595_00 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RF_1RC0LE_1LC0LD_1LA0RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0LF_1LC0RE_1RC0RD_1RA0LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10595_01 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RF_1RC0LE_1LC0LD_1LA0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0LF_1LC0RE_1RC0RD_1RA0LB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10595_02 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RF_1RC0LE_1LC0LD_1LF0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0LF_1LC0RE_1RC0RD_1RF0LB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10595_03 : ~halts (TM_from_str "1RB1RA_1RC1LG_1RD1RE_1LC1LF_1RA0LD_---1LE_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10595_04 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0RF_1RC0LE_1LC0LD_1LA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1RD0LF_1LC0RE_1RC0RD_1RA0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10595_05 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_0LE1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10595_06 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_0LE1LD_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10595_07 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_0LE1LD_0RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10595_08 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_0LE1LD_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10595_09 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_0LE1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10595_10 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RF_0LA0LE_1LC1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_10595_11 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD0RA_1LE0RG_1LA1LF_1RD1LD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10595_12 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD0RG_1LE0LF_1RA0LF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10595_13 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD0RG_1LE0LF_1RA1RF_0LA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10595_14 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD1RG_1RE0LF_1LF1LA_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.
