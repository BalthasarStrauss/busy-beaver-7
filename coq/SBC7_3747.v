(* SBC7_3747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3747_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0RG_1LA0RF_1LD1RD_1RC0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3747_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LC1RD_1LB1RF_0LD1LA_1RG---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3747_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0LA_1RF1LC_0RG0LD_0RB---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_3747_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RE_1LA1RD_0RF0LC_0RG---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3747_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RG_1RA1LD_0RB0RF_1LC0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3747_05 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RG_1RA1LD_0RB0RF_1LC0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3747_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RG_1RA1LD_0RB0RF_1LC0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3747_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1LE_1LA1LD_1LD0LF_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_0RD1RE_1RA1RD_1RD0RF_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_3747_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1LE_1LA1LD_1LD0LF_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_0RD1RE_1RA1RD_1RD0RF_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3747_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RA_0LA1RD_0RG0RF_1LD---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3747_10 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RA_0LE1LC_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_3747_11 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RA_0LE1LC_1RF1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3747_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RA_0LE1RD_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3747_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RA_1RF1LC_0RG0LC_0RB---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3747_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
