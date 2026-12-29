(* SBC7_4234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RE_1LA1LE_0RG1LD_0LE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LE_1RA1RE_0LG1RD_0RE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RE_1LA1LE_0RG1LD_0LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LE_1RA1RE_0LG1RD_0RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RE_1LA1LE_1RG1LD_0LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LE_1RA1RE_1LG1RD_0RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4234_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1RB0LE_1LA1LC_---1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4234_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1RB0LE_1LD1LC_---1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4234_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1RB0LE_1LD1LC_---1LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4234_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1RB1LE_0RG1RA_---1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4234_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_1RB1LE_1RF1RA_---1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LA_0RF1LE_1RG0LD_0LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RA_0LF1RE_1LG0RD_0RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4234_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LA_1LA1LE_---1LD_0LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RA_1RA1RE_---1RD_0RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LA_1LA1LE_0RG1LD_0LE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RA_1RA1RE_0LG1RD_0RE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LA_1LA1LE_0RG1LD_0LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RA_1RA1RE_0LG1RD_0RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LA_1LA1LE_1RG1LD_0LE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RA_1RA1RE_1LG1RD_0RE0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LG_1LA1LE_0RC1LD_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RG_1RA1RE_0LC1RD_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4234_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1LG_1LA1LE_0RC1LD_0LE0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1RG_1RA1RE_0LC1RD_0RE0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
