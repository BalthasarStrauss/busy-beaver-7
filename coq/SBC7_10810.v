(* SBC7_10810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10810_00 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF1LE_1LF---_1RC1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF1RE_1RF---_1LC1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10810_01 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF1LE_1LF---_1RC1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF1RE_1RF---_1LC1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10810_02 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF1LE_1LF---_1RC1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF1RE_1RF---_1LC1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10810_03 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF1LE_1LF---_1RG1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF1RE_1RF---_1LG1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10810_04 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1RC1LE_1LF0LC_0RE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1LC1RE_1RF0RC_0LE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10810_05 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RE_1RF1LA_0RF0LC_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10810_06 : ~halts (TM_from_str "1RB1RC_0LA1LC_1RD0RA_1LE0RA_1LF0LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1LD0LA_1RE0LA_1RF0RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10810_07 : ~halts (TM_from_str "1RB1RC_0LA1LC_1RD0RC_1LE0RA_1RC0LF_1LE0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10810_08 : ~halts (TM_from_str "1RB1RC_0LA1LC_1RD0RC_1LE0RA_1RC0LF_1LE1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10810_09 : ~halts (TM_from_str "1RB1RC_0LA1LD_0RD0RF_0LE1RA_1LA1LG_1LD---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10810_10 : ~halts (TM_from_str "1RB1RC_0LA1LD_0RD0RF_0LE1RA_1LA1LG_1LD---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10810_11 : ~halts (TM_from_str "1RB1RC_0LA1LD_0RD1RE_1RE1RA_1LF---_1RD0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10810_12 : ~halts (TM_from_str "1RB1RC_0LA1LD_0RD1RF_0LE1RA_1LA1LG_1LG---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10810_13 : ~halts (TM_from_str "1RB1RC_0LA1LD_0RD1RF_0LE1RA_1LA1LG_1LG---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10810_14 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB0RA_1LE0RA_1RC1LF_0LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB0LA_1RE0LA_1LC1RF_0RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
