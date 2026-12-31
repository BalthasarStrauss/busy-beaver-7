(* SBC7_8260.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8260) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA0LG_0RF1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA0RG_0LF1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA1LG_0RF1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA1RG_0LF1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1LA1LG_0RG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1RA1RG_0LG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_0LB0LG_0LD0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_0RB0RG_0RD0LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_0LB1LG_0LD0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_0RB1RG_0RD0LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_0LF0RG_0RB0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_0RF0LG_0LB0LE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8260_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_0LF1LG_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_0RF1RG_0LC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA0LF_0RF0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA0RF_0LF0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA0LG_---1RE_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA0RG_---1LE_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA0LG_---1RE_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA0RG_---1LE_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA0LG_---1RE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA0RG_---1LE_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA1LF_0RB0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA1RF_0LB0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8260_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA1LF_1RB1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA1RF_1LB1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=- *)
Lemma sbc7_8260_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LB_0LE0LG_0RA0RE_---0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RB_0RE0RG_0LA0LE_---0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8260_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LD_1LE0RA_1LA0LG_1RB1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RD_1RE0LA_1RA0RG_1LB1LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
