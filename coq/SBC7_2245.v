(* SBC7_2245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2245_00 : ~halts (TM_from_str "1RB0LC_1LC0LE_---0LD_1RA0LA_1RG0RF_1RE0RA_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_2245_01 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LA0LD_1RA1LA_0RF0RE_1RG---_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_2245_02 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LA0LD_1RA1LA_1RG0RF_0RE---_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2245_03 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD0LD_1RA0LA_0RG0RF_1RE---_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2245_04 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD0LD_1RA0LA_1RF0RE_0RG---_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2245_05 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LD0LB_0RB1LA_1LF0RG_1RE0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2245_06 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LD0LB_0RB1RF_1LF0RG_1RE0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2245_07 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RE0LD_1LA0LG_1RF0RE_1LA0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2245_08 : ~halts (TM_from_str "1RB0LC_1LC0LE_1RG0RD_---1LE_1RF1LF_0LG0RC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_1LG0LD_---1RE_1LF1RF_0RG0LC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2245_09 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LD0LD_1RE1LG_1RB0LF_---0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RD0RD_1LE1RG_1LB0RF_---0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2245_10 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LD0LD_1RE1LG_1RB0LF_---0RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RD0RD_1LE1RG_1LB0RF_---0LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2245_11 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LD1LB_1RE1LG_0RB0LF_0RD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RD1RB_1LE1RG_0LB0RF_0LD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2245_12 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LE1RD_0LG0LA_1RF1LB_0RG---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RE1LD_0RG0RA_1LF1RB_0LG---_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2245_13 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LF0LD_1RE---_0RB1RE_0RD1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RF0RD_1LE---_0LB1LE_0LD1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2245_14 : ~halts (TM_from_str "1RB0LC_1LC0LF_0RA1LD_1RE0LG_1LA0RE_---1RD_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0LA1RD_1LE0RG_1RA0LE_---1LD_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
