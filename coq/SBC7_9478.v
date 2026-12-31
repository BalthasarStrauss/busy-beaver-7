(* SBC7_9478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9478_00 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RF1RD_0LF0LA_1LD1RG_1LB0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RE_1LF1LD_0RF0RA_1RD1LG_1RB0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9478_01 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RG0LD_1RA0LG_---0RF_1RD0RA_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9478_02 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RG0LD_1RA0LG_---0RF_1RD0RA_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9478_03 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0LE0RE_1LF0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0RE0LE_1RF0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9478_04 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RE0LC_1LF0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LE0RC_1RF0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9478_05 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RE0RE_1LF0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LE0LE_1RF0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9478_06 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_1LC0RE_1LF0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_1RC0LE_1RF0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_9478_07 : ~halts (TM_from_str "1RB1LE_1LC0LF_1LE1RD_0RG1RE_0LB0RC_1RC1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_9478_08 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RA0LD_0RC0LG_1LF0LC_1RE0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LA0RD_0LC0RG_1RF0RC_1LE0LD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_9478_09 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RG1RD_0LG1LA_0RB---_1LD1LF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_1LG1LD_0RG1RA_0LB---_1RD1RF_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9478_10 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0RD_0RE1RD_1LF1LB_1LA0LD_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---0LD_0LE1LD_1RF1RB_1RA0RD_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9478_11 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0RD_0RE1RD_1LF1LB_1LA0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---0LD_0LE1LD_1RF1RB_1RA0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9478_12 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0RD_0RE1RD_1LF1LB_1LA0RD_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---0LD_0LE1LD_1RF1RB_1RA0LD_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9478_13 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0RD_0RE1RD_1LF1LB_1LA0RE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---0LD_0LE1LD_1RF1RB_1RA0LE_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9478_14 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0RD_0RE1RD_1LF1LB_1LA0RE_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---0LD_0LE1LD_1RF1RB_1RA0LE_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
