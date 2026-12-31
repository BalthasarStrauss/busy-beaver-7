(* SBC7_9628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9628_00 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD1LA_0LE1RC_0RF0LG_1LG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD1RA_0RE1LC_0LF0RG_1RG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_9628_01 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RA_---1RA_0RG0LF_0LC1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RD_1RB0LA_---1LA_0LG0RF_0RC1RA_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9628_02 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RG_1LG0LE_1RF---_0LC0LF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9628_03 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD---_1RA0LB_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9628_04 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RG_1RA1RE_1LB0RF_0RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9628_05 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RE_0RE0RG_1LF1RC_0LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9628_06 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD1RF_0RE0LA_1LA0RC_0RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9628_07 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD1RF_0RE0LA_1LA0RC_0RE0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9628_08 : ~halts (TM_from_str "1RB1LE_1RC1LE_0LD0LG_---0RE_1LF1RC_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RE_0RD0RG_---0LE_1RF1LC_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9628_09 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD---_1LE1RF_0LB1RF_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9628_10 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_9628_11 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0RE_1LA0RG_1LF1RC_0LA0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9628_12 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD0LG_---0LA_1LF1RC_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RE_1RD0RG_---0RA_1RF1LC_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_9628_13 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0RE0RG_1LF1RF_0LA0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9628_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG0LC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG0RC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
