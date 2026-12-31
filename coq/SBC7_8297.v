(* SBC7_8297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8297_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE0RF_0LB1RG_1RE1RB_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE0LF_0RB1LG_1LE1LB_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8297_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0LE_1LE0RF_0LB0LG_0LA1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0RE_1RE0LF_0RB0RG_0RA1LB_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8297_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RD_1LE0RF_0LB0LE_0LA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LD_1RE0LF_0RB0RE_0RA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8297_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RD_1LE0RF_0LB0LG_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LD_1RE0LF_0RB0RG_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_8297_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RD_1LE0RF_1LB0LE_0LA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LD_1RE0LF_1RB0RE_0RA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8297_05 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RD_1LE0RF_1LB0LG_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LD_1RE0LF_1RB0RG_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8297_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RF_1LE0RF_0LB0LE_0LA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LF_1RE0LF_0RB0RE_0RA1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8297_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RF_1LE0RF_0LB0LG_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LF_1RE0LF_0RB0RG_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8297_08 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RG_1LE0RF_0LB0LE_0LA1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LG_1RE0LF_0RB0RE_0RA1LB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8297_09 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RG_1LE0RF_0LB0LE_0LA1RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LG_1RE0LF_0RB0RE_0RA1LB_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8297_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RG_1LE0RF_0LB0LE_0LA1RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LG_1RE0LF_0RB0RE_0RA1LB_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8297_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RA_1LE0RF_0LB0LG_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LA_1RE0LF_0RB0RG_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8297_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RG_1LE0RF_0LB0LE_0LA1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LG_1RE0LF_0RB0RE_0RA1LB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8297_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RG_1LE0RF_0LB0LE_0LA1RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LG_1RE0LF_0RB0RE_0RA1LB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8297_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RF_1RC0LE_0RC1RA_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
