(* SBC7_11918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11918_00 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1RA---_0RG0LA_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11918_01 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1RC---_0RG0LA_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11918_02 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0LE0LF_1RF---_0RG0LA_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111101 d1a=1111 *)
Lemma sbc7_11918_03 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0RE0LF_1LB0RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111101 d1a=1111 *)
Lemma sbc7_11918_04 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0RE0LF_1LB0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111101 d1a=1111 *)
Lemma sbc7_11918_05 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_0RE0LF_1LB0RB_0RE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11918_06 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_1LE0LF_1LB---_0RG0LA_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11918_07 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_1LE0LF_1LB0RB_0RE0LG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_11918_08 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LA1LD_1LE0LF_1RF---_0RG0LA_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11918_09 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11918_10 : ~halts (TM_from_str "1RB1RF_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11918_11 : ~halts (TM_from_str "1RB1RF_0LC1RA_1RD0RB_1RE0LE_1LA0RC_---1LG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11918_12 : ~halts (TM_from_str "1RB1RF_0LC1RB_---1LD_1RE0LG_1RA1LE_0RG0RA_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11918_13 : ~halts (TM_from_str "1RB1RF_0LC1RB_0RA1LD_1LE0LG_1LC0LB_0RD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_0LA1RD_1RE0RG_1RC0RB_0LD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11918_14 : ~halts (TM_from_str "1RB1RF_0LC1RB_0RA1LD_1LE1LG_1LC0LB_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_0LA1RD_1RE1RG_1RC0RB_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
