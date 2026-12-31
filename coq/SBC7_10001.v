(* SBC7_10001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10001_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_0RE1RB_1LB1LC_0LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RD_0LE1LB_1RB1RC_0RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10001_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_0RE1RB_1LB1LC_0LE1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RD_0LE1LB_1RB1RC_0RE1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10001_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_0RE1RB_1LB1LC_0LE1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RD_0LE1LB_1RB1RC_0RE1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RB_1LE0RC_0LA---_0LG0RC_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LB_1RE0LC_0RA---_0RG0LC_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RB_1LE0RC_0LA---_0LG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LB_1RE0LC_0RA---_0RG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RB_1LE0RC_0LA---_0LG1LE_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LB_1RE0LC_0RA---_0RG1RE_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RB_1LE0RC_0LA---_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LB_1RE0LC_0RA---_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LD1RB_1LE0RE_0LA0RB_0LG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RD1LB_1RE0LE_0RA0LB_0RG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LD1RB_1LE0RE_0LA0RE_0LG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RD1LB_1RE0LE_0RA0LE_0RG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE0RB_1RC1RG_0RA0LB_1LA---_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10001_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE0RB_1RC1RG_0RA0LB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_10001_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LA_---0RE_1RA0LG_1RE0RC_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RA_---0LE_1LA0RG_1LE0LC_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_10001_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LA_---0RE_1RA0LG_1RE0RC_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RA_---0LE_1LA0RG_1LE0LC_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_10001_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LA_---0RE_1RA0LG_1RE1RB_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RA_---0LE_1LA0RG_1LE1LB_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_10001_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LA_---0RE_1RA0LG_1RE1RB_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RE1RA_---0LE_1LA0RG_1LE1LB_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.
