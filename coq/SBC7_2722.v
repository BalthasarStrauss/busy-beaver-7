(* SBC7_2722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2722_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LA_0LA1RE_1RF0RG_0LG0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2722_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LA_0LA1RE_1RF0RG_1LC0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2722_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LD_0LE0RG_1LF---_1LA0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LD1RD_0RE0LG_1RF---_1RA0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2722_03 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LD_0LE0RG_1LF---_1LA0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LD1RD_0RE0LG_1RF---_1RA0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2722_04 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LD_0LE1RG_1LF---_1LA0RA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LD1RD_0RE1LG_1RF---_1RA0LA_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2722_05 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA0RG_1RB1RF_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2722_06 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RB1RF_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2722_07 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2722_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE0LD_1LA1LC_1RG1RF_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_2722_09 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_0RE1LF_1LB---_0LE0RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2722_10 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0LC_1LA0LG_0RA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0RC_1RA0RG_0LA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2722_11 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0LC_1LA0LG_0RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0RC_1RA0RG_0LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2722_12 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0LG_1LA0LF_0LA1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0RG_1RA0RF_0RA1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2722_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0RA_1LA0LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0LA_1RA0RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2722_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE0RA_1LA0LG_0RA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE0LA_1RA0RG_0LA0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
