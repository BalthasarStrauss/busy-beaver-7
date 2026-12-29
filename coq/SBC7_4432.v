(* SBC7_4432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4432_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE---_1RF0RF_0RB1RC_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_4432_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE0RC_1LF---_0LA1LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1LB_1LE0LC_1RF---_0RA1RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_4432_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE0RC_1LF---_0LA1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1LB_1LE0LC_1RF---_0RA1RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_4432_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE0RC_1LF---_0LA1LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1LB_1LE0LC_1RF---_0RA1RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4432_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE0RC_1LF---_1LA1LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1LB_1LE0LC_1RF---_1RA1RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4432_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE0RC_1LF---_1LA1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1LB_1LE0LC_1RF---_1RA1RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4432_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1RB_1RE0RC_1LF---_1LA1LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1LB_1LE0LC_1RF---_1RA1RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4432_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB0LD_1RE0LF_1RB0RC_1LA---_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4432_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB0LD_1RE0LF_1RB0RC_1LA---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4432_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB0LD_1RE1LF_1RB0RC_0RA---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4432_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB0LD_1RE1LF_1RB0RC_0RG---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4432_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB1RB_1RE1RA_1RF0RC_0LG---_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4432_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB1RB_1RE1RA_1RF0RC_1LD---_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4432_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RB1RB_1RE1RA_1RF0RC_1LG---_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4432_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RC1LD_0LE1RF_1RF1LB_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0LC1RD_0RE1LF_1LF1RB_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
