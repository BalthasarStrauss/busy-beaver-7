(* SBC7_8424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8424_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_0LB0LE_0LC---_0RG0RF_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8424_01 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_1LD0LE_0LC---_0RG0RF_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8424_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RE_0LG0LE_1LC0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8424_03 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RE_1LG0LE_1LC0RF_0RB0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_8424_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0LC0LE_1LD0LC_0RA0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LG_0RC0RE_1RD0RC_0LA0RA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8424_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RD1LE_0RF---_0RB0LG_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8424_06 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RF0LE_1LC---_0RB0LG_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8424_07 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RF1LE_0RA---_0RB0LG_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8424_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0RF1LE_0RF---_0RB0LG_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8424_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LF_1LG0LE_0RF---_0LD0RB_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RF_1RG0RE_0LF---_0RD0LB_1LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_8424_10 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LG_0LE0RA_1LC0LE_0LD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RG_0RE0LA_1RC0RE_0RD1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_8424_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LG_0LE0RA_1LC0RF_0LD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RG_0RE0LA_1RC0LF_0RD1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8424_12 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LG_1RF0LE_1LC0LD_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RG_1LF0RE_1RC0RD_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8424_13 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1LG_1RF0LE_1LC0LE_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1RG_1LF0RE_1RC0RE_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_8424_14 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RG_0LF0LE_1RF---_0RB1LC_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LG_0RF0RE_1LF---_0LB1RC_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
