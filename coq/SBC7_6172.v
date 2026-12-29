(* SBC7_6172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6172_00 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RF_0LE1RG_1RF1LC_0LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0LF_0RE1LG_1LF1RC_0RA1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6172_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LA_0LE0RA_1RB1LC_0LD1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RA_0RE0LA_1LB1RC_0RD1RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6172_02 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LA_0LE0RA_1RC1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RA_0RE0LA_1LC1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6172_03 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LA_0LE0RA_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RA_0RE0LA_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6172_04 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LA_1LE0RE_1RA1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RA_1RE0LE_1LA1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6172_05 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LE_0LE---_1RG1LF_0LB1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RE_0RE---_1LG1RF_0RB1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6172_06 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LF_0LE---_0LF1LD_1RG1LC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1RF_0RE---_0RF1RD_1LG1RC_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6172_07 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0LE0RG_0RF1LD_0LA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6172_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0LE0RG_1RB0RF_0LC---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6172_09 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0LE0RG_1RF1LD_0LA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6172_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0RE0RD_0RC1LF_0LG---_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6172_11 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0RE0RD_0RC1LF_0LG---_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6172_12 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_1LE---_1RA1LF_0LB0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_1RE---_1LA1RF_0RB0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6172_13 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_1LE---_1RA1LF_0LB0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_1RE---_1LA1RF_0RB0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6172_14 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_1LE0LC_1LG0LA_0LD---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_1RE0RC_1RG0RA_0RD---_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
