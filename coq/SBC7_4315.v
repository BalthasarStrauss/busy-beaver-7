(* SBC7_4315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4315_00 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RF0LD_1LE1LA_1RC0RG_1LE---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4315_01 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RF0LD_1RE1LA_1RC0RG_1LE---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1001 d1a=1001 *)
Lemma sbc7_4315_02 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RF0RD_0LE0LA_1RC1LD_1LA1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_0LF0LD_0RE0RA_1LC1RD_1RA1LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;1;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_4315_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LA0RD_1RE---_0RC0RA_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4315_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RB_1LE0RB_1LA1LG_0RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD0LB_1RE0LB_1RA1RG_0LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4315_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RC_0LE0RB_1LA---_0RA0LF_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4315_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RC_0LE0RB_1LA---_0RA0RD_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4315_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RC_0LE0RB_1LA---_0RA0RD_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4315_08 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RC_0LE0RB_1LA---_0RA1LA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4315_09 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD0RC_0LE0RB_1LA---_0RA1LA_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4315_10 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1LD_1LE0RB_1LA1LG_0RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1RD_1RE0LB_1RA1RG_0LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4315_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4315_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RA1LD_1LE0RB_0LC0RA_0RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4315_13 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RA1LD_1LE0RB_0LC0RA_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4315_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RB1LD_1LE0RB_1LA1LG_0RA1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LB1RD_1RE0LB_1RA1RG_0LA1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
