(* SBC7_11224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11224_00 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE0RF_1LB1RC_0LA1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11224_01 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE0RF_1LB1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11224_02 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE1LB_1LB1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11224_03 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RF0LD_0RE1RB_1LB1RG_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11224_04 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1RC_1RF1LE_0LC0LG_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11224_05 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1RC_1RF1LE_0LC1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11224_06 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LF_1LD0RG_---1LB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RF_1RD0LG_---1RB_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11224_07 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RE0LD_1LA0LF_1LD1RG_---1LB_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LE0RD_1RA0RF_1RD1LG_---1RB_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11224_08 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RF0LD_1LA1LG_1LC0RE_1LD1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_0LF0RD_1RA1RG_1RC0LE_1RD1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11224_09 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RF1RD_1LE0RC_1RF0LB_0LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11224_10 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0LD_0LC0LG_1LF0RF_1LA0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_1RA0RD_0RC0RG_1RF0LF_1RA0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11224_11 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0LD_1LA1LF_1RF1RB_1LG1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_1RA0RD_1RA1RF_1LF1LB_1RG1RB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11224_12 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0LD_1LC0RA_1RG0RF_0LC---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11224_13 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0LD_1LC1LC_1RC0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11224_14 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LA0RD_0RB1LF_0RF---_1RG0LB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
