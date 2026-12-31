(* SBC7_8250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8250_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LF1RB_1LE0RC_0LA1RG_0RE0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RF1LB_1RE0LC_0RA1LG_0LE0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8250_01 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LG1RB_1LE0RE_0LA0RF_1LA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0RG1LB_1RE0LE_0RA0LF_1RA0RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_8250_02 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA0LC_1RE0RC_1LF0LE_1LA1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA0RC_1LE0LC_1RF0RE_1RA1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_8250_03 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA0LC_1RE0RC_1LF0LG_1LA1LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA0RC_1LE0LC_1RF0RG_1RA1RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_8250_04 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1RB_1RE0RC_1LF0LE_0LA1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA1LB_1LE0LC_1RF0RE_0RA1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_8250_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1RB_1RE0RC_1LF0LE_1LA1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA1LB_1LE0LC_1RF0RE_1RA1RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_8250_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1RB_1RE0RC_1LF0LG_0LA1LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA1LB_1LE0LC_1RF0RG_0RA1RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_8250_07 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RG1RB_1RE0RC_1LF0LE_0LA1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LG1LB_1LE0LC_1RF0RE_0RA1RE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_8250_08 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RG1RB_1RE0RC_1LF0LE_0LA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_0LG1LB_1LE0LC_1RF0RE_0RA1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8250_09 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA0LB_0RC0RE_1RF---_0RB0RG_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8250_10 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1LB_1RF0RE_0RA1RB_1LC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1RB_1LF0LE_0LA1LB_1RC0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8250_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1LB_1RF0RE_0RG1RB_1LC0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1RB_1LF0LE_0LG1LB_1RC0RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8250_12 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_1LE0RC_0LA0LF_0RF0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_1RE0LC_0RA0RF_0LF0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8250_13 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_1LE0RC_0LA0RF_---0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_1RE0LC_0RA0LF_---0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8250_14 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LA1RB_1LE0RC_0LA1RF_---0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LD_1RA1LB_1RE0LC_0RA1LF_---0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
