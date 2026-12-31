(* SBC7_12459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12459_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RA_1LB1RE_1LD0RF_0RC1LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12459_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RA_1LE1RD_0LC1LF_1RD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LA_1RE1LD_0RC1RF_1LD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_12459_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RA---_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LA---_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_12459_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RA---_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LA---_1LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_12459_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RA---_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LA---_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12459_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RF1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LF1LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12459_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RF1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LF1LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12459_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC1LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12459_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RE_1LF1LB_0LD---_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12459_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_---0LE_1LF0LC_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12459_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RF_0LC0LE_1RA1LE_0RB---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=- *)
Lemma sbc7_12459_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_0LE1RC_1LC1LF_1RE0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RE_0RE1LC_1RC1RF_1LE0LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_12459_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_0LE1RE_1LC1LF_1RE0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB1RE_0RE1LE_1RC1RF_1LE0LA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_12459_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_0LF1LB_1RF1RE_1RA0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_12459_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_0LF1LB_1RF1RE_1RA1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.
