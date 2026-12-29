(* SBC7_5965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5965_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1RG_1RB---_0RG1RG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5965_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1RE1LD_1RB1LG_1RA0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5965_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0RD_1LE0LD_1LB0RB_1LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0LD_1RE0RD_1RB0LB_1RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5965_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA1LD_0LB0RD_1RB---_1RG0LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA1RD_0RB0LD_1LB---_1LG0RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5965_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA1LD_0LB1RB_1RB---_1RG0LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA1RD_0RB1LB_1LB---_1LG0RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5965_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LA_1LB1RB_1RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB0RD_0RE0RA_1RB1LB_1LA0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5965_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LA_1LB1RB_1RA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB0RD_0RE0RA_1RB1LB_1LA0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5965_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0RG_1RA0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5965_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0RG_1RA0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5965_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0RG_1RA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5965_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0RG_1RA1RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5965_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB1RB_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5965_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB1RB_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5965_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB1RB_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5965_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB1RB_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
