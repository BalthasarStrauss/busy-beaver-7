(* SBC7_8073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1RG_0RF---_1RA0RB_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1RG_0RF---_1RA0RB_0LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_02 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1RG_0RF---_1RA0RB_0LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_03 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1RG_0RF---_1RA0RB_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8073_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8073_05 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LE1RF_1RB1RC_0RB0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8073_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_1LE0RF_1RG0RF_---0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8073_07 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_1LE1LC_1RG0RF_---0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=11 *)
Lemma sbc7_8073_08 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_1RC1LF_0RD0RG_0RF1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_09 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RF_0RD1LE_0LA0RB_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RF_1RE1LB_0RB1LF_1RB0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8073_11 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RF_1RE1RF_0RB1LF_1RB0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8073_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RG_1LE0LF_0LA0LF_0RG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RD1LG_1RE0RF_0RA0RF_0LG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8073_13 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RG_1LE0LF_0LA1RA_0RG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RD1LG_1RE0RF_0RA1LA_0LG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8073_14 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0RF_1LE0RA_0LB1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD0LF_1RE0LA_0RB1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.
