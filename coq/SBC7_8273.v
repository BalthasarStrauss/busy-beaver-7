(* SBC7_8273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_---1LE_0LF0LC_0LG0RC_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_---1RE_0RF0RC_0RG0LC_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8273_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_---1LE_0LF0LG_1LC0RC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_---1RE_0RF0RG_1RC0LC_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A D (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_0LG1LE_0LF0LC_0LD0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_0RG1RE_0RF0RC_0RD0LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_0LG1LE_0LF0LC_0LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_0RG1RE_0RF0RC_0RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_0LG1LE_0LF0LC_0LD0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_0RG1RE_0RF0RC_0RD0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_0RG1LE_0LF0LC_0LD0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_0LG1RE_0RF0RC_0RD0LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_0RG1LE_0LF0LC_0LD0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_0LG1RE_0RF0RC_0RD0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_1LG1LE_0LF0LC_0LD0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_1RG1RE_0RF0RC_0RD0LC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_08 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_1RG1LE_0LF0LC_0LD0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_1LG1RE_0RF0RC_0RD0LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_09 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_1RG1LE_0LF0LC_0LD0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_1LG1RE_0RF0RC_0RD0LC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_10 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RG1LA_---1LE_0LF0LC_0LB0RC_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LG1RA_---1RE_0RF0RC_0RB0LC_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8273_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RG1LA_---1LE_0LF0LC_1LC0RC_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LG1RA_---1RE_0RF0RC_1RC0LC_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8273_12 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0LB_1LE---_1LA0LF_1LG0RF_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0RB_1RE---_1RA0RF_1RG0LF_0LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8273_13 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0RA_0LE0LF_1LA0RA_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0LA_0RE0RF_1RA0LA_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8273_14 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RD0RB_1LE1LG_1LA0LF_0LA1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LC_0LD0LB_1RE1RG_1RA0RF_0RA1RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
