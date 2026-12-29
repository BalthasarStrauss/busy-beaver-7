(* SBC7_4465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4465_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4465_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4465_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LB0LG_0RA---_0RA1RG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_1RB0RG_0LA---_0LA1LG_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4465_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LB1LF_0RA---_0RA1RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_1RB1RF_0LA---_0LA1LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4465_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LE---_0RF0LG_0RA0LB_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4465_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_---0LB_1LA0RA_1RE1RC_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0LD_---0RB_1RA0LA_1LE1LC_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0LE_1LA1LB_1RC1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0LE_1LA1LB_1RC1RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0LE_1LA1LB_1RC1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0RB_1LA1LB_1RC1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0RD_1LA0LB_1RD0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0RD_1LA0LB_1RD1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4465_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_0RB0RD_1LA0LB_1RD1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4465_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_1RE1LF_0RB1LB_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RF0RD_1LE1RF_0LB1RB_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4465_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE---_1LF0RD_0RG0LB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA0RD_0RE---_1RF0LD_0LG0RB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
